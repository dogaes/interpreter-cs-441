#lang racket

;; CS 441 - Program 3: The Interpreter
;;
;; This file only holds the NEW Program 3 code. It reuses my earlier work:
;;   parser.rkt      Program 2 lexer + parser   -> tokenize, parse-program
;;   program 1.rkt   Program 1 3VL evaluator    -> eval-expr  (unchanged)
;; Keep all three files (and the Testfiles) in the same folder.
;;
;; Pipeline:
;;   source text --tokenize--> tokens --parse-program--> parser AST
;;     --lower-program--> Program 1 shaped AST --interpret-program--> env
;;
;; Two engines, kept separate:
;;   eval-expr       (Program 1) expression -> (lit value), never changes env
;;   interpret-stmt  (this file) statement  -> (next env) | (yielded v env)
;;
;; How to run (press Run, then type at the prompt):
;;   (run-all-tests)                  ; built-in test suite
;;   (run-test-files)                 ; Testfile-1..5
;;   (run-file "Testfile-1.txt")
;;   (run-string "program p { 5 => x; x + 2 => y; }")
;;   (run-string "..." #:trace #t)    ; also print every call / yield

(require "parser.rkt"             ; Program 2
         "evaluator.rkt")         ; Program 1

;; 1. LOWERING: parser AST -> core AST
;; The Program 2 parser and the Program 1 evaluator were written separately
;; and use different node shapes. This pass converts the parser's tree into
;; the shapes Program 1's eval-expr expects, once, before running:
;;   10              -> (lit 10)
;;   (str "hi")      -> (lit "hi")
;;   yes / no / maybe-> (lit yes) ...
;;   (+ a b)         -> (binary-op "+" a b)
;;   (neg e)         -> (binary-op "-" (lit 0) e)     unary minus
;;   (not e), (var x), (call f args) keep their shape (parts lowered)
;; Statements keep their shape; only the expressions inside change.

(define (lower-expr e)
  (match e
    [(? number? n)          `(lit ,n)]
    [`(str ,s)              `(lit ,s)]
    [(or 'yes 'no 'maybe)   `(lit ,e)]
    [`(var ,x)              e]
    [`(not ,x)              `(not ,(lower-expr x))]
    [`(neg ,x)              `(binary-op "-" (lit 0) ,(lower-expr x))]   ; -x  =  0 - x
    [`(call ,name ,args)    `(call ,name ,(map lower-expr args))]
    [`(,op ,l ,r)           `(binary-op ,(symbol->string op) ,(lower-expr l) ,(lower-expr r))]))

(define (lower-stmt s)
  (match s
    [`(assign ,e ,id)        `(assign ,(lower-expr e) ,id)]
    [`(choose ,g ,yes-b ,no-b) `(choose ,(lower-expr g) ,(map lower-stmt yes-b) ,(map lower-stmt no-b))]
    [`(loop-until ,g ,body)  `(loop-until ,(lower-expr g) ,(map lower-stmt body))]
    [`(yield ,e)             `(yield ,(lower-expr e))]
    [`(call ,name ,args)     (lower-expr s)]))

(define (lower-decl d)
  (match d
    [`(decl ,ids ,type) d]
    [`(routine ,name ,params ,type ,decls ,body)
     `(routine ,name ,params ,type ,(map lower-decl decls) ,(map lower-stmt body))]))

(define (lower-program p)
  (match p
    [`(program ,name ,decls ,stmts)
     `(program ,name ,(map lower-decl decls) ,(map lower-stmt stmts))]))

;; 2. ENVIRONMENT: a chain of scope frames
;;
;; An environment is a LIST OF FRAMES; each frame is an immutable hash.
;;   global only:        (list #hash(("x" . (lit 3))))
;;   inside a routine:   (list #hash(("x" . (lit "hello")))    <- local
;;                             #hash(("x" . (lit 3))))         <- global
;; Lookup scans left (innermost) to right (global). Nothing is mutated:
;; every change builds a new list of frames.

(define (mk-lit v)     (list 'lit v))                       ; same shape as Program 1
(define (lit-value l)  (cadr l))
(define (lit-node? v)  (and (pair? v) (eq? (car v) 'lit)))

;; Find a name, innermost frame first. Unbound -> (lit maybe).
(define (env-lookup env name)
  (cond
    [(null? env) (mk-lit 'maybe)]
    [(hash-has-key? (car env) name) (hash-ref (car env) name)]
    [else (env-lookup (cdr env) name)]))

;; Create (or overwrite) a binding in the CURRENT (innermost) frame.
(define (env-define env name val)
  (cons (hash-set (car env) name val) (cdr env)))

;; Assignment rule: update the innermost frame where the name ALREADY
;; exists (possibly an outer/global frame). If no frame has it, create it
;; in the current frame.
(define (env-update env name val)
  (define (update-existing frames)       ; new frames, or #f if not found
    (cond
      [(null? frames) #f]
      [(hash-has-key? (car frames) name)
       (cons (hash-set (car frames) name val) (cdr frames))]
      [else
       (let ([rest (update-existing (cdr frames))])
         (and rest (cons (car frames) rest)))]))
  (or (update-existing env) (env-define env name val)))

(define (push-frame env frame) (cons frame env))   ; enter a routine
(define (pop-frame env)        (cdr env))           ; leave a routine

;; Process a declaration list (top of a program or routine body):
;;   (decl ids type) -> each id bound to (lit maybe) in the current frame
;;                      (declared but not yet assigned = unknown)
;;   (routine ...)   -> a closure stored in the current frame. It records
;;                      its DEFINING DEPTH (how many frames existed where
;;                      it was declared). That depth is its lexical anchor.
(define (declare env decls)
  (for/fold ([env env]) ([d decls])
    (match d
      [`(decl ,ids ,_type)
       (for/fold ([env env]) ([id ids]) (env-define env id (mk-lit 'maybe)))]
      [`(routine ,name ,params ,_type ,body-decls ,body)
       (env-define env name `(closure ,params ,body-decls ,body ,(length env)))])))

;; 3. CALLING PROGRAM 1's eval-expr
;; Program 1's (eval-expr ast env) is used UNCHANGED. It expects:
;;   - env as ONE flat hash of name -> raw value   (hash "x" 5)
;;   - no routine calls inside the expression
;; So before each evaluation, (evaluate expr env):
;;   a. runs every (call ...) inside expr and replaces it with its result
;;      (eager evaluation: arguments and calls are resolved first), and
;;   b. flattens the frame list into one hash. Frames are merged global
;;      first, local last, so a local x hides a global x.
;; eval-expr itself never sees or changes the frame list.

(define (evaluate expr env)
  (eval-expr (resolve-calls expr env) (flatten-env env)))

;; Replace every routine call in an expression with (lit result).
(define (resolve-calls expr env)
  (match expr
    [`(call ,name ,args)
     (define-values (result _caller-env) (invoke-routine name args env))
     result]
    [`(not ,e)                 `(not ,(resolve-calls e env))]
    [`(binary-op ,op ,l ,r)    `(binary-op ,op ,(resolve-calls l env) ,(resolve-calls r env))]
    [_                         expr]))

;; Frame list -> one flat hash of raw values. Routines are left out, so a
;; routine name used as a variable reads as unbound (maybe).
(define (flatten-env env)
  (for*/fold ([flat (hash)]) ([frame (reverse env)]          ; global first
                              [(name v) (in-hash frame)]
                              #:when (lit-node? v))
    (hash-set flat name (lit-value v))))

;; 4. ROUTINE CALLS (activation records)
;; (invoke-routine name arg-exprs env) -> (values result caller-env-after)
;;
;; 1. Argument freeze: evaluate every argument in the CALLER's env (eager).
;; 2. Lexical anchor: the new frame's parent is the routine's DEFINING
;;    scope, not the caller's. Cut the caller's env back to the routine's
;;    defining depth, so the caller's own locals are invisible.
;; 3. Activation: push a fresh frame of param -> value, add the routine's
;;    own declarations, run the body.
;; 4. Yield: a (yielded v env) signal carries the result. Falling off the
;;    end without a yield gives (lit maybe).
;; 5. Pop the frame and put the (possibly updated) outer frames back under
;;    the caller's frames, so assignments to globals survive.
;; Unknown routine or wrong number of arguments -> (lit maybe), no crash.

(define trace? (make-parameter #f))   ; on with (run-string ... #:trace #t)

(define (invoke-routine name arg-exprs env)
  (match (env-lookup env name)
    [`(closure ,params ,decls ,body ,depth)
     #:when (= (length params) (length arg-exprs))
     ;; 1. argument freeze
     (define arg-vals (map (lambda (e) (evaluate e env)) arg-exprs))
     ;; 2. lexical anchor
     (define cut         (- (length env) depth))
     (define caller-only (take env cut))     ; frames the callee must NOT see
     (define parent      (drop env cut))     ; the routine's defining scope
     ;; 3. activation frame
     (define frame
       (for/fold ([h (hash)]) ([p params] [v arg-vals])
         (match p [`(param ,id ,_type) (hash-set h id v)])))
     (define callee-env (declare (push-frame parent frame) decls))
     (when (trace?)
       (printf "  CALL ~a~a  push frame ~a  (frames: ~a)\n"
               name (map lit-value arg-vals) (frame->list frame) (length callee-env)))
     ;; 4. run the body, catch the yield signal
     (define-values (result final-env)
       (match (interpret-stmts body callee-env)
         [`(yielded ,v ,e) (values v e)]
         [`(next ,e)       (values (mk-lit 'maybe) e)]))
     (when (trace?)
       (printf "  YIELD ~a from ~a  pop frame ~a\n"
               (lit-value result) name (frame->list (car final-env))))
     ;; 5. pop the frame, put the outer frames back under the caller's
     (values result (append caller-only (pop-frame final-env)))]
    [_
     (when (trace?) (printf "  CALL ~a failed (unknown routine or wrong arity) -> maybe\n" name))
     (values (mk-lit 'maybe) env)]))

;; 5. STATEMENT RUNNER  (interpret-stmt ast env)
;; Returns a tagged signal, never a plain value:
;;   (next env)          normal: go on to the next statement
;;   (yielded val env)   a yield was hit: stop and pass val upward

(define (interpret-stmt ast env)
  (match ast
    ;; ASSIGNMENT whose right side is a call: run it at statement level so
    ;; changes the routine makes to globals are kept.
    [`(assign (call ,name ,args) ,id)
     (let-values ([(v env2) (invoke-routine name args env)])
       `(next ,(env-update env2 id v)))]

    ;; ASSIGNMENT:  <expr> => id.  A maybe result is stored like any value.
    [`(assign ,expr ,id)
     `(next ,(env-update env id (evaluate expr env)))]

    ;; CALL STATEMENT:  invoke f(...);  result discarded, state kept
    [`(call ,name ,args)
     (let-values ([(_result env2) (invoke-routine name args env)])
       `(next ,env2))]

    ;; SELECTION: yes -> match block, no -> otherwise block,
    ;; maybe (or a non-boolean) -> skip both branches.
    [`(choose ,guard ,match-block ,otherwise-block)
     (match (lit-value (evaluate guard env))
       ['yes (interpret-stmts match-block env)]
       ['no  (interpret-stmts otherwise-block env)]
       [_    `(next ,env)])]

    ;; ITERATION
    [`(loop-until ,guard ,body) (run-loop guard body env)]

    ;; YIELD: raise the signal; enclosing blocks pass it straight up
    [`(yield ,expr) `(yielded ,(evaluate expr env) ,env)]))

;; loop until [guard] do { body }
;;   yes   -> stop, keep the state built so far
;;   no    -> run the body, then check the guard again
;;   maybe -> stop at once (avoids an indeterminate infinite loop)
;; A yield inside the body ends the loop and is passed upward.
;; Tail-recursive, so long loops don't grow the Racket stack.
(define (run-loop guard body env)
  (match (lit-value (evaluate guard env))
    ['no (match (interpret-stmts body env)
           [`(next ,env2) (run-loop guard body env2)]
           [yield-signal  yield-signal])]
    [_ `(next ,env)]))

;; Run a statement list in order; stop early if a statement yields.
(define (interpret-stmts stmts env)
  (if (null? stmts)
      `(next ,env)
      (match (interpret-stmt (car stmts) env)
        [`(next ,env2) (interpret-stmts (cdr stmts) env2)]
        [yield-signal  yield-signal])))

;; Run a whole (lowered) program; returns the final environment.
(define (interpret-program ast)
  (match ast
    [`(program ,_name ,decls ,stmts)
     (define global-env (declare (list (hash)) decls))
     (match (interpret-stmts stmts global-env)
       [`(next ,env)       env]
       [`(yielded ,_ ,env) env])]))   ; a top-level yield just ends the program

;; 6. DRIVERS AND OUTPUT

;; A frame's variables as a list: (("x" 5) ("y" 7)). Routines hidden.
;; (Hash tables have no fixed order, so the variables may print in any order.)
(define (frame->list frame)
  (for/list ([(k v) (in-hash frame)] #:when (lit-node? v))
    (list k (lit-value v))))

;; Print a value the way the language writes it: strings in backticks.
(define (show-value v)
  (if (string? v) (format "`~a`" v) (format "~a" v)))

;; Lex, parse, lower, run. Prints and returns the global variables.
;; A syntax error is printed instead of crashing.
(define (run-string src #:trace [trace-on #f] #:quiet [quiet #f])
  (with-handlers ([exn:fail? (lambda (e)
                               (unless quiet (displayln (exn-message e)))
                               (exn-message e))])
    (parameterize ([trace? trace-on])
      (define ast (lower-program (parse-program (tokenize (string->list src) 1))))
      (define final-env (interpret-program ast))
      (define state (frame->list (last final-env)))
      (unless quiet
        (printf "Final global state:\n")
        (for ([b state]) (printf "  ~a = ~a\n" (first b) (show-value (second b)))))
      state)))

(define (run-file path #:trace [trace-on #f])
  (run-string (file->string path) #:trace trace-on))

;; Run the five Program 2 test files through the interpreter.
(define (run-test-files)
  (for ([i (in-range 1 6)])
    (define path (format "Testfile-~a.txt" i))
    (printf "\n===== ~a =====\n" path)
    (if (file-exists? path) (run-file path) (printf "(file not found)\n"))))

;; 7. TEST SUITE
;; Each test: name, source program, (name value) pairs that must appear in
;; the final global state.

(define tests
  (list
   ;; --- Global mutability ---
   (list "1. Sequence keeps state (x: 5, y: 7)"
         "program t { 5 => x; x + 2 => y; }"
         '(("x" 5) ("y" 7)))

   ;; --- 3VL integrity: maybe overwrites and spreads ---
   (list "2. Divide by zero stores maybe, and it spreads"
         "program t { 10 => z; z / 0 => z; z + 1 => w; }"
         '(("w" maybe) ("z" maybe)))
   (list "3. Unbound variable -> maybe"
         "program t { ghost + 2 => r; }"
         '(("r" maybe)))
   (list "4. Kleene logic table"
         "program t { yes and maybe => a; no and maybe => b; yes or maybe => c;
                      no or maybe => d; not maybe => e; not no => f; }"
         '(("a" maybe) ("b" no) ("c" yes) ("d" maybe) ("e" maybe) ("f" yes)))
   (list "5. Type mismatch is maybe, not a crash"
         "program t { 5 > `Hello` => t1; `a` + 1 => t2; `ab` ~ `cd` => t3; }"
         '(("t1" maybe) ("t2" maybe) ("t3" "abcd")))

   ;; --- Selection ---
   (list "6. choose: yes runs match, no runs otherwise"
         "program t { 0 => a; 0 => b;
                      choose [3 > 1] match { 1 => a; } otherwise { 2 => a; };
                      choose [3 < 1] match { 1 => b; } otherwise { 2 => b; }; }"
         '(("a" 1) ("b" 2)))
   (list "7. choose with maybe guard skips BOTH branches"
         "program t { 0 => hits;
                      choose [ghost > 3] match { 1 => hits; } otherwise { 2 => hits; };
                      99 => after; }"
         '(("after" 99) ("hits" 0)))

   ;; --- Iteration ---
   (list "8. loop until counts 1..5"
         "program t { 0 => i; 0 => total;
                      loop until [i >= 5] do { i + 1 => i; total + i => total; }; }"
         '(("i" 5) ("total" 15)))
   (list "9. loop with maybe guard halts immediately (no hang)"
         "program t { 0 => i; loop until [ghost] do { i + 1 => i; }; 1 => done; }"
         '(("done" 1) ("i" 0)))
   (list "10. guard turns maybe mid-loop -> loop stops"
         "program t { 0 => i;
                      loop until [i > 100] do {
                        i + 1 => i;
                        choose [i == 3] match { i / 0 => i; };
                      }; }"
         '(("i" maybe)))
   (list "11. empty loop body and empty blocks"
         "program t { 1 => i; loop until [yes] do { }; choose [yes] match { }; }"
         '(("i" 1)))

   ;; --- Scope / variable isolation ---
   (list "12. Local decl shadows global; global untouched"
         "program t {
            decl x as int;
            routine shadow(n : int) returns int {
              decl x as string;
              `local` => x;
              n + n => n;
              yield n;
            }
            3 => x;
            invoke shadow(x) => result;
          }"
         '(("result" 6) ("x" 3)))
   (list "13. Parameter named like a global doesn't leak"
         "program t {
            routine bump(x : int) returns int { x + 100 => x; yield x; }
            7 => x;
            invoke bump(x) => y;
          }"
         '(("x" 7) ("y" 107)))
   (list "14. Routine updates a global it doesn't shadow"
         "program t {
            routine tick() returns int { counter + 1 => counter; yield counter; }
            0 => counter;
            invoke tick(); invoke tick();
            invoke tick() => last;
          }"
         '(("counter" 3) ("last" 3)))
   (list "15. Caller's locals are invisible to callee (lexical scope)"
         "program t {
            routine peek() returns int { yield secret; }
            routine outer() returns int {
              decl secret as int;
              42 => secret;
              yield invoke peek();
            }
            invoke outer() => r;
          }"
         '(("r" maybe)))

   ;; --- Yield / calls ---
   (list "16. yield bubbles out of a loop inside a choose"
         "program t {
            routine findFirst(limit : int) returns int {
              decl k as int;
              0 => k;
              loop until [k > limit] do {
                choose [k * k > 20] match { yield k; };
                k + 1 => k;
              };
              yield 0 - 1;
            }
            invoke findFirst(10) => r;
          }"
         '(("r" 5)))
   (list "17. Recursion: factorial"
         "program t {
            routine fact(n : int) returns int {
              choose [n <= 1] match { yield 1; };
              yield n * invoke fact(n - 1);
            }
            invoke fact(5) => f;
          }"
         '(("f" 120)))
   (list "18. Unknown routine / wrong arity / no yield -> maybe"
         "program t {
            routine noYield(a : int) returns int { a => b; }
            invoke nothing(1) => q1;
            invoke noYield(1, 2) => q2;
            invoke noYield(1) => q3;
          }"
         '(("q1" maybe) ("q2" maybe) ("q3" maybe)))

   ;; --- Program 1 features still work inside the interpreter ---
   (list "19. Program 1 algebra rules: z - z and x * 0"
         "program t { 99 => z; z - z => a; ghost * 0 => b; 10 / 4 => c; }"
         '(("a" 0) ("b" 0) ("c" 5/2)))

   ;; --- Keywords as names still work at run time ---
   (list "20. Keywords used as variable names"
         "program t { 5 => choose; choose * 2 => match;
                      loop until [choose > 7] do { choose + 1 => choose; }; }"
         '(("choose" 8) ("match" 10)))
   ;; --- Fixes from Program 2 grading feedback ---
   (list "21. Unary signs: -5, -x, +3, double negative"
         "program t { -5 => x; -x => y; +3 => z; 10 - -3 => w; -(2 + 3) * 2 => v; -ghost => u; }"
         '(("x" -5) ("y" 5) ("z" 3) ("w" 13) ("v" -10) ("u" maybe)))
   (list "22. yield as a variable before an operator"
         "program t { 4 => yield; yield * 2 => x; yield - 1 => y;
                      yes => yield; yield and no => z; }"
         '(("x" 8) ("y" 3) ("z" no)))
   (list "23. yield still returns inside routines (incl. yield -1)"
         "program t {
            routine neg1() returns int { yield -1; }
            routine twice(n : int) returns int { yield n * 2; }
            invoke neg1() => a; invoke twice(-4) => b;
          }"
         '(("a" -1) ("b" -8)))
   (list "24. Empty program"
         "program t { }"
         '())))

;; Run every test; print PASS/FAIL and a summary.
(define (run-all-tests)
  (define passed
    (for/sum ([t tests])
      (match-define (list name src expected) t)
      (define state (run-string src #:quiet #t))
      (define ok? (and (list? state)
                       (andmap (lambda (pair) (member pair state)) expected)))
      (printf "~a  ~a\n" (if ok? "PASS" "FAIL") name)
      (unless ok? (printf "      expected ~s\n      got      ~s\n" expected state))
      (if ok? 1 0)))
  (printf "\n~a / ~a tests passed\n" passed (length tests)))