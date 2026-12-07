#lang racket

;; Used by Program 3 (interpreter.rkt): the lexer and the parser entry points.
(provide tokenize parse-program parse-string)

;; CS 441 Program 2: Recursive Descent Parser

;; A token records what kind it is, what it says, and which line it is on
(struct token (type value line))

;; Every syntax error (lexer or parser) is reported through this one function
(define (syntax-error line msg)
  (error (format "Syntax error on line ~a: ~a" line msg)))

;; PART 1: LEXER

(define two-char-ops '("=>" "==" "/=" "<=" ">="))
(define op-chars     (string->list "+-*/<>~"))
(define punct-chars  (string->list "()[]{},;:"))

;; The lexer: match on the front of the character list.
;; Order matters: newline before whitespace, "--" before "-", and
;; two-character operators before one-character ones.
(define (tokenize chars line)
  (match chars
    ;; END OF INPUT
    ['() (list (token 'EOF "end of file" line))]

    ;; NEWLINE: skip it, count the line
    [(cons #\newline rest) (tokenize rest (+ line 1))]

    ;; OTHER WHITESPACE: spaces, tabs, \r from Windows line endings
    [(cons (? char-whitespace?) rest) (tokenize rest line)]

    ;; COMMENT: "--" to end of line (newline kept so it is still counted)
    [(list* #\- #\- _)
     (tokenize (dropf chars (lambda (c) (not (char=? c #\newline)))) line)]

    ;; WORD: letter, then letters/digits. Every word is an ID, even keywords
    [(cons (? char-alphabetic?) _)
     (define word (takef chars (lambda (c) (or (char-alphabetic? c) (char-numeric? c)))))
     (cons (token 'ID (list->string word) line)
           (tokenize (drop chars (length word)) line))]

    ;; NUMBER: digits, optionally "." followed by more digits
    [(cons (? char-numeric?) _)
     (define whole (takef chars char-numeric?))
     (match (drop chars (length whole))
       ;; "." followed by a digit: a REAL like 100.0
       [(cons #\. (and frac-start (cons (? char-numeric?) _)))
        (define frac (takef frac-start char-numeric?))
        (define text (string-append (list->string whole) "." (list->string frac)))
        (cons (token 'REAL (string->number text) line)
              (tokenize (drop frac-start (length frac)) line))]
       ;; otherwise an INT
       [rest
        (cons (token 'INT (string->number (list->string whole)) line)
              (tokenize rest line))])]

    ;; STRING: everything between two backticks
    [(cons #\` after-tick)
     (define body  (takef after-tick (lambda (c) (not (char=? c #\`)))))
     (define after (drop after-tick (length body)))
     (when (null? after)
       (syntax-error line "string is never closed (missing `)"))
     (cons (token 'STRING (list->string body) line)
           (tokenize (cdr after)
                     (+ line (count (lambda (c) (char=? c #\newline)) body))))]

    ;; TWO-CHARACTER OPERATOR (checked before one-char ops, so <= stays whole)
    [(list* a b rest) #:when (member (string a b) two-char-ops)
     (cons (token 'OP (string a b) line) (tokenize rest line))]

    ;; ONE-CHARACTER OPERATOR
    [(cons (? (lambda (c) (memv c op-chars)) c) rest)
     (cons (token 'OP (string c) line) (tokenize rest line))]

    ;; PUNCTUATION
    [(cons (? (lambda (c) (memv c punct-chars)) c) rest)
     (cons (token 'PUNCT (string c) line) (tokenize rest line))]

    [(cons c _) (syntax-error line (format "unexpected character '~a'" c))]))

(define (lex-file path)
  (tokenize (string->list (file->string path)) 1))

;; PART 2: PARSER HELPERS
;; Every parse function takes the remaining tokens and returns TWO values:
;; the tree it built, and the tokens left over

;; Is this token the word w?  (how soft keywords are checked)
(define (word? tok w)
  (and (eq? (token-type tok) 'ID) (string=? (token-value tok) w)))

;; Is this token the symbol s, like ";" or "{"?
(define (sym? tok s)
  (and (memq (token-type tok) '(OP PUNCT)) (equal? (token-value tok) s)))

;; Report "expected X but found Y" at this token's line
(define (expected-error tok expected)
  (syntax-error (token-line tok)
             (format "expected ~a but found '~a'" expected (token-value tok))))

;; Require a symbol / word; return the tokens after it
(define (expect-sym tokens s)
  (if (sym? (car tokens) s) (cdr tokens) (expected-error (car tokens) (format "'~a'" s))))

(define (expect-word tokens w)
  (if (word? (car tokens) w) (cdr tokens) (expected-error (car tokens) (format "'~a'" w))))

;; Peek two tokens ahead without running off the end
(define (second-token tokens)
  (if (pair? (cdr tokens)) (cadr tokens) (car tokens)))

;; PROGRAM
;; <program> ::= "program" <identifier> "{" <declaration_list> <statement_list> "}"
;; "program" is only a keyword as the very first token of the file

(define (parse-program tokens)
  (define t1 (expect-word tokens "program"))
  (define-values (name t2) (parse-identifier t1))
  (define t3 (expect-sym t2 "{"))
  (define-values (decls t4) (parse-declaration-list t3))
  (define-values (stmts t5) (parse-statement-list t4))
  (define t6 (expect-sym t5 "}"))
  (unless (eq? (token-type (car t6)) 'EOF)
    (expected-error (car t6) "end of file"))
  `(program ,name ,decls ,stmts))

;; DECLARATIONS

;; <declaration_list> ::= <var_decl_list> <proc_decl_list>
(define (parse-declaration-list tokens)
  (define-values (vars t1) (parse-var-decl-list tokens))
  (define-values (procs t2) (parse-proc-decl-list t1))
  (values (append vars procs) t2))

;; <identifier> ::= <letter> <alphanumeric_list>
(define (parse-identifier tokens)
  (if (eq? (token-type (car tokens)) 'ID)
      (values (token-value (car tokens)) (cdr tokens))
      (expected-error (car tokens) "an identifier")))

;; <identifier_list> ::= <identifier> | <identifier> "," <identifier_list>
(define (parse-identifier-list tokens)
  (define-values (id t1) (parse-identifier tokens))
  (if (sym? (car t1) ",")
      (let-values ([(ids t2) (parse-identifier-list (cdr t1))])
        (values (cons id ids) t2))
      (values (list id) t1)))

;; <type> ::= "int" | "real" | "bool" | "string"   (also accepts "boolean",
;; since the spec text says boolean but the grammar says bool)
(define (parse-type tokens)
  (define tok (car tokens))
  (match (token-value tok)
    [(or "int" "real" "string") #:when (eq? (token-type tok) 'ID)
     (values (string->symbol (token-value tok)) (cdr tokens))]
    [(or "bool" "boolean") #:when (eq? (token-type tok) 'ID)
     (values 'bool (cdr tokens))]
    [_ (expected-error tok "a type (int, real, bool, string)")]))

;; <var_decl_list> ::= <var_declaration> <var_decl_list> | ""
(define (parse-var-decl-list tokens)
  (if (word? (car tokens) "decl")
      (let*-values ([(d t1)  (parse-var-declaration tokens)]
                    [(ds t2) (parse-var-decl-list t1)])
        (values (cons d ds) t2))
      (values '() tokens)))

;; <var_declaration> ::= "decl" <identifier_list> "as" <type> ";"
(define (parse-var-declaration tokens)
  (define t1 (expect-word tokens "decl"))
  (define-values (ids t2) (parse-identifier-list t1))
  (define t3 (expect-word t2 "as"))
  (define-values (type t4) (parse-type t3))
  (values `(decl ,ids ,type) (expect-sym t4 ";")))

;; <proc_decl_list> ::= <proc_declaration> <proc_decl_list> | ""
(define (parse-proc-decl-list tokens)
  (if (and (word? (car tokens) "routine")
           (eq? (token-type (second-token tokens)) 'ID))
      (let*-values ([(p t1)  (parse-proc-declaration tokens)]
                    [(ps t2) (parse-proc-decl-list t1)])
        (values (cons p ps) t2))
      (values '() tokens)))

;; <proc_declaration> ::= "routine" <identifier> <formal_params> "returns" <type>
;;                        "{" <declaration_list> <statement_list> "}"
;; "returns" is only checked here, right after the ")" of the parameters
(define (parse-proc-declaration tokens)
  (define t1 (expect-word tokens "routine"))
  (define-values (name t2) (parse-identifier t1))
  (define-values (params t3) (parse-formal-params t2))
  (define t4 (expect-word t3 "returns"))
  (define-values (type t5) (parse-type t4))
  (define t6 (expect-sym t5 "{"))
  (define-values (decls t7) (parse-declaration-list t6))
  (define-values (body t8) (parse-statement-list t7))
  (values `(routine ,name ,params ,type ,decls ,body) (expect-sym t8 "}")))

;; <formal_params> ::= "(" <param_list> ")" | "()"
(define (parse-formal-params tokens)
  (define t1 (expect-sym tokens "("))
  (if (sym? (car t1) ")")
      (values '() (cdr t1))
      (let-values ([(ps t2) (parse-param-list t1)])
        (values ps (expect-sym t2 ")")))))

;; <param_list> ::= <param> | <param> "," <param_list>
(define (parse-param-list tokens)
  (define-values (p t1) (parse-param tokens))
  (if (sym? (car t1) ",")
      (let-values ([(ps t2) (parse-param-list (cdr t1))])
        (values (cons p ps) t2))
      (values (list p) t1)))

;; <param> ::= <identifier> ":" <type>
(define (parse-param tokens)
  (define-values (id t1) (parse-identifier tokens))
  (define-values (type t2) (parse-type (expect-sym t1 ":")))
  (values `(param ,id ,type) t2))

;; PART 3: STATEMENTS  (where the context rules for keywords live)

;; <statement_list> ::= <statement> ";" <statement_list> | <statement> ";"
;; Stops at "}" (end of block) or end of file.
(define (parse-statement-list tokens)
  (if (or (sym? (car tokens) "}") (eq? (token-type (car tokens)) 'EOF))
      (values '() tokens)
      (let*-values ([(s t1)  (parse-statement tokens)]
                    [(t2)    (expect-sym t1 ";")]
                    [(ss t3) (parse-statement-list t2)])
        (values (if (eq? s 'empty) ss (cons s ss)) t3))))

;; <statement> ::= <assignment_stmt> | <conditional_stmt> | <loop_stmt>
;;               | <call_stmt> | <return_stmt> | <empty_stmt>
;; Matches on TWO tokens (this one and the next) to decide whether a word
;; is acting as a keyword here or is just a variable name.
(define (parse-statement tokens)
  (match* ((car tokens) (second-token tokens))
    [((token 'PUNCT ";" _) _)
     (values 'empty tokens)]
    [((token 'ID "decl" _) _)
     (expected-error (car tokens) "a statement (declarations go at the top of a block)")]
    [((token 'ID "choose" _) (token 'PUNCT "[" _))
     (parse-conditional tokens)]
    [((token 'ID "loop" _) (token 'ID "until" _))
     (parse-loop tokens)]
    [((token 'ID "yield" _) (? starts-expression?))
     (parse-return-or-assignment tokens)]
    [(_ _)
     (parse-assignment-or-call tokens)]))

;; Can this token begin an expression? "and"/"or" can't: after "yield"
;; they are operators, so "yield and b => c" uses yield as a variable.
(define (starts-expression? tok)
  (match tok
    [(token (or 'INT 'REAL 'STRING) _ _) #t]
    [(token 'ID (or "and" "or") _)       #f]
    [(token 'ID _ _)                     #t]
    [(token 'PUNCT "(" _)                #t]
    [(token 'OP (or "-" "+") _)          #t]
    [_                                   #f]))

;; "yield" followed by something that can start an expression.
;;   yield x + 1;       -> return statement
;;   yield * 2 => x;    -> never gets here ("*" can't start an expression)
;;   yield - 1 => x;    -> looks like a return of -1, but "=>" follows,
;;                         so re-parse it as an assignment using yield.
(define (parse-return-or-assignment tokens)
  (define-values (e rest) (parse-expression (cdr tokens)))
  (if (sym? (car rest) "=>")
      (parse-assignment-or-call tokens)
      (values `(yield ,e) rest)))

;; <assignment_stmt> ::= <expression> "=>" <identifier>
;; <call_stmt>       ::= "invoke" <identifier> <actual_params>
;; A call is parsed as an expression, so "invoke f(x) => y;" also works
(define (parse-assignment-or-call tokens)
  (define-values (e t1) (parse-expression tokens))
  (match* (e (car t1))
    [(_ (token 'OP "=>" _))
     (let-values ([(id t2) (parse-identifier (cdr t1))])
       (values `(assign ,e ,id) t2))]
    [(`(call ,_ ,_) _) (values e t1)]
    [(_ tok)           (expected-error tok "'=>'")]))

;; <conditional_stmt> ::= "choose" "[" <expression> "]" "match" "{" <statement_list> "}"
;;                        [ "otherwise" "{" <statement_list> "}" ]
;; "match" is only a keyword here, right after the "]"
(define (parse-conditional tokens)
  (define t1 (expect-sym (expect-word tokens "choose") "["))
  (define-values (condition t2) (parse-expression t1))
  (define t3 (expect-word (expect-sym t2 "]") "match"))
  (define-values (then-part t4) (parse-block t3))
  (if (word? (car t4) "otherwise")
      (let-values ([(else-part t5) (parse-block (cdr t4))])
        (values `(choose ,condition ,then-part ,else-part) t5))
      (values `(choose ,condition ,then-part ()) t4)))

;; <loop_stmt> ::= "loop" "until" "[" <expression> "]" "do" "{" <statement_list> "}"
;; "until" only right after "loop"; "do" only right after the "]"
(define (parse-loop tokens)
  (define t1 (expect-sym (expect-word (expect-word tokens "loop") "until") "["))
  (define-values (condition t2) (parse-expression t1))
  (define t3 (expect-word (expect-sym t2 "]") "do"))
  (define-values (body t4) (parse-block t3))
  (values `(loop-until ,condition ,body) t4))

;; <return_stmt> ::= "yield" <expression>
(define (parse-return tokens)
  (define-values (e t1) (parse-expression (expect-word tokens "yield")))
  (values `(yield ,e) t1))

;; "{" <statement_list> "}"  -- shared by choose and loop
(define (parse-block tokens)
  (define-values (stmts t1) (parse-statement-list (expect-sym tokens "{")))
  (values stmts (expect-sym t1 "}")))

;; PART 4: EXPRESSIONS
;; One function per precedence level; lower levels bind tighter:
;;   expression (relop) > simple_expr (addop) > term (mulop) > factor

(define (relop? tok)
  (match tok
    [(token 'OP (or "==" "/=" "<" "<=" ">" ">=") _) #t]
    [_ #f]))

;; <addop> ::= "+" | "-" | "or" | "~"
(define (addop? tok)
  (match tok
    [(token 'OP (or "+" "-" "~") _) #t]
    [(token 'ID "or" _)             #t]
    [_                              #f]))

;; <mulop> ::= "*" | "/" | "and"
(define (mulop? tok)
  (match tok
    [(token 'OP (or "*" "/") _) #t]
    [(token 'ID "and" _)        #t]
    [_                          #f]))

(define (op-symbol tok) (string->symbol (token-value tok)))

;; <expression> ::= <simple_expr> | <simple_expr> <relop> <simple_expr>
(define (parse-expression tokens)
  (define-values (left t1) (parse-simple-expr tokens))
  (if (relop? (car t1))
      (let-values ([(right t2) (parse-simple-expr (cdr t1))])
        (values (list (op-symbol (car t1)) left right) t2))
      (values left t1)))

;; parse-left-assoc: parse  operand (op operand)*  building the tree to the LEFT,
;; so a - b - c becomes (- (- a b) c), not the grammar's right-recursive
;; a - (b - c).
(define (parse-left-assoc parse-operand op? tokens)
  (define-values (first t1) (parse-operand tokens))
  (let loop ([left first] [ts t1])
    (if (op? (car ts))
        (let-values ([(right ts2) (parse-operand (cdr ts))])
          (loop (list (op-symbol (car ts)) left right) ts2))
        (values left ts))))

;; <simple_expr> ::= <term> | <term> <addop> <simple_expr>
(define (parse-simple-expr tokens) (parse-left-assoc parse-term addop? tokens))

;; <term> ::= <factor> | <factor> <mulop> <term>
(define (parse-term tokens) (parse-left-assoc parse-factor mulop? tokens))

;; <factor> ::= <identifier> | <int_literal> | <real_literal> | <bool_literal>
;;            | <string_literal> | "(" <expression> ")" | "not" <factor>
;; plus "invoke" <identifier> <actual_params>, so calls can be used as values,
;; plus unary signs: "-" <factor> and "+" <factor>.
(define (parse-factor tokens)
  (match* ((car tokens) (second-token tokens))
    [((token (or 'INT 'REAL) n _) _)
     (values n (cdr tokens))]
    [((token 'STRING s _) _)
     (values `(str ,s) (cdr tokens))]
    [((token 'PUNCT "(" _) _)
     (let-values ([(e t1) (parse-expression (cdr tokens))])
       (values e (expect-sym t1 ")")))]
    ;; UNARY MINUS on a number: fold straight into a negative literal (-5)
    [((token 'OP "-" _) (token (or 'INT 'REAL) n _))
     (values (- n) (cddr tokens))]
    ;; UNARY MINUS on anything else (-x, -(a + b)): a (neg ...) node
    [((token 'OP "-" _) _)
     (let-values ([(f t1) (parse-factor (cdr tokens))])
       (values `(neg ,f) t1))]
    ;; UNARY PLUS changes nothing
    [((token 'OP "+" _) _)
     (parse-factor (cdr tokens))]
    [((token 'ID "not" _) (? starts-expression?))
     (let-values ([(f t1) (parse-factor (cdr tokens))])
       (values `(not ,f) t1))]
    [((token 'ID "invoke" _) (token 'ID _ _))
     (parse-call tokens)]
    [((token 'ID (and v (or "yes" "no" "maybe")) _) _)
     (values (string->symbol v) (cdr tokens))]
    [((token 'ID name _) _)
     (values `(var ,name) (cdr tokens))]
    [(tok _)
     (expected-error tok "a value or expression")]))

;; "invoke" <identifier> <actual_params>
;; <actual_params> ::= "(" <expression_list> ")" | "()"
(define (parse-call tokens)
  (define-values (name t1) (parse-identifier (expect-word tokens "invoke")))
  (define t2 (expect-sym t1 "("))
  (if (sym? (car t2) ")")
      (values `(call ,name ()) (cdr t2))
      (let-values ([(args t3) (parse-expression-list t2)])
        (values `(call ,name ,args) (expect-sym t3 ")")))))

;; <expression_list> ::= <expression> | <expression> "," <expression_list>
(define (parse-expression-list tokens)
  (define-values (e t1) (parse-expression tokens))
  (if (sym? (car t1) ",")
      (let-values ([(es t2) (parse-expression-list (cdr t1))])
        (values (cons e es) t2))
      (values (list e) t1)))

;; PART 5: DRIVER

;; parse-file: parse a file and print its tree, or print the syntax error
(define (parse-file path)
  (with-handlers ([exn:fail? (lambda (e) (displayln (exn-message e)))])
    (pretty-print (parse-program (lex-file path)))))

;; Parse a few statements typed directly, for quick demos:
;;   (parse-string "a - b - c => x;")
(define (parse-string s)
  (with-handlers ([exn:fail? (lambda (e) (exn-message e))])
    (define-values (stmts leftover) (parse-statement-list (tokenize (string->list s) 1)))
    stmts))

;; Run all five test files
(define (run-all-tests)
  (for ([i (in-range 1 6)])
    (define path (format "Testfile-~a.txt" i))
    (printf "\n ~a \n" path)
    (parse-file path)))