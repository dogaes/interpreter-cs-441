#lang racket

(provide eval-expr)

(define (mk-lit v) (list 'lit v))

(define (unwrap node)
  (match node
    [`(lit ,v) v]
    [_ (error 'eval "expected a fully-evaluated literal, got: ~v" node)]))

(define (zero-lit? node)
  (match node [`(lit 0) #t] [_ #f]))

(define (variable-node? node)
  (match node [`(var ,_) #t] [_ #f]))

(define (like-terms-difference left right)
  (match (list left right)
    [(list `(binary-op "*" (lit ,(? number? n1)) ,e1)
           `(binary-op "*" (lit ,(? number? n2)) ,e2))
     #:when (equal? e1 e2)
     `(binary-op "*" (lit ,(- n1 n2)) ,e1)]
    [_ #f]))

(define (truth? v) (or (eq? v 'yes) (eq? v 'no) (eq? v 'maybe)))

(define (truth-and a b)
  (cond [(or (eq? a 'no) (eq? b 'no)) 'no]
        [(and (eq? a 'yes) (eq? b 'yes)) 'yes]
        [else 'maybe]))
    
(define (truth-or  a b)
  (cond [(or (eq? a 'yes) (eq? b 'yes)) 'yes]
        [(and (eq? a 'no) (eq? b 'no)) 'no]
        [else 'maybe]))
  
(define (truth-not a)
  (cond [(eq? a 'yes) 'no]
        [(eq? a 'no) 'yes]
        [else 'maybe]))

(define (eval-arith op l r)
  (cond
    [(not (and (number? l) (number? r))) 'maybe]
    [(string=? op "+") (+ l r)]
    [(string=? op "-") (- l r)]
    [(string=? op "*") (* l r)]
    [(string=? op "/") (if (zero? r) 'maybe (/ l r))]))

(define (eval-concat l r)
  (if (and (string? l) (string? r))
      (string-append l r)
      'maybe))

(define (eval-relational op l r)
  (define (as-truth b) (if b 'yes 'no))
  (cond
    [(and (number? l) (number? r))
     (as-truth
      (cond [(string=? op "==") (= l r)]
            [(string=? op "/=") (not (= l r))]
            [(string=? op "<")  (< l r)]
            [(string=? op "<=") (<= l r)]
            [(string=? op ">")  (> l r)]
            [(string=? op ">=") (>= l r)]))]
    [(and (string? l) (string? r))
     (as-truth
      (cond [(string=? op "==") (string=? l r)]
            [(string=? op "/=") (not (string=? l r))]
            [(string=? op "<")  (string<? l r)]
            [(string=? op "<=") (string<=? l r)]
            [(string=? op ">")  (string>? l r)]
            [(string=? op ">=") (string>=? l r)]))]
    [else 'maybe]))

(define (eval-logical op l r)
  (cond
    [(not (and (truth? l) (truth? r))) 'maybe]
    [(string=? op "and") (truth-and l r)]
    [(string=? op "or")  (truth-or l r)]))
 
(define (eval-binary-op op l r)
  (cond
    [(member op '("+" "-" "*" "/"))              (eval-arith op l r)]
    [(string=? op "~")                            (eval-concat l r)]
    [(member op '("==" "/=" "<" "<=" ">" ">="))   (eval-relational op l r)]
    [(member op '("and" "or"))                    (eval-logical op l r)]
    [else (error 'eval "unrecognized operator string: ~v" op)]))
 
(define (eval-expr expr env)
  (match expr
 
    [`(lit ,val) (mk-lit val)]
 
    [`(var ,id)
     (mk-lit (hash-ref env id (lambda () 'maybe)))]
 
    [`(not ,e)
     (define v (unwrap (eval-expr e env)))
     (mk-lit (if (truth? v) (truth-not v) 'maybe))]
 
    [`(binary-op ,op ,left ,right)
     (eval-binary-node op left right env)]
 
    [else (error 'eval "invalid AST node structure: ~v" expr)]))
 
(define (eval-binary-node op left right env)
  (cond
    [(and (string=? op "*") (or (zero-lit? left) (zero-lit? right)))
     (mk-lit 0)]
 
    [(and (string=? op "-") (variable-node? left) (variable-node? right)
          (equal? left right))
     (mk-lit 0)]
 
    [(like-terms-difference left right)
     => (lambda (simplified) (eval-expr simplified env))]
 
    [else
     (define lval (unwrap (eval-expr left env)))
     (define rval (unwrap (eval-expr right env)))
     (mk-lit (eval-binary-op op lval rval))]))
 
(module+ main
  (define (demo label expr [env (hash)])
    (printf "~a\n  ~v\n  = ~v\n\n" label expr (eval-expr expr env)))
 
  (demo "Literal number" '(lit 42))
  (demo "Literal truth"  '(lit maybe))
 
  (demo "x + 0, x bound -- identity resolves through a variable lookup"
        '(binary-op "+" (var "x") (lit 0)) (hash "x" 42))
 
  (demo "z - z -- identity fires WITHOUT touching the environment"
        '(binary-op "-" (var "z") (var "z")) (hash "z" 99))
 
  (demo "6A - 3A -- combine like terms, then evaluate the reduced form"
        '(binary-op "-"
                     (binary-op "*" (lit 6) (var "A"))
                     (binary-op "*" (lit 3) (var "A")))
        (hash "A" 10))
 
  (demo "Division by zero gracefully degrades to maybe"
        '(binary-op "/" (lit 10) (lit 0)))
 
  (demo "maybe propagates through 'and' but 'no' still dominates"
        '(binary-op "and" (var "unbound_flag") (lit no)))
 
  (demo "maybe propagates through 'or' but 'yes' still dominates"
        '(binary-op "or"
                     (binary-op "+" (lit 5) (lit "hello"))
                     (lit yes)))
 
  (demo "not (10 / 0) -- maybe negated is still maybe"
        '(not (binary-op "/" (lit 10) (lit 0))))
 
  (demo "Handout Example B: (score >= 75.0) and not flag"
        '(binary-op "and"
                     (binary-op ">=" (var "score") (lit 75.0))
                     (not (var "flag")))
        (hash "score" 80.0 "flag" 'no)))


(module+ test
  (require rackunit)
 
  (check-equal? (eval-expr '(lit 42) (hash)) '(lit 42))
  (check-equal? (eval-expr '(lit "hi") (hash)) '(lit "hi"))
  (check-equal? (eval-expr '(lit yes) (hash)) '(lit yes))
  (check-equal? (eval-expr '(lit no) (hash)) '(lit no))
  (check-equal? (eval-expr '(lit maybe) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(var "x") (hash "x" 5)) '(lit 5))
  (check-equal? (eval-expr '(var "x") (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "+" (lit 2) (lit 3)) (hash)) '(lit 5))
  (check-equal? (eval-expr '(binary-op "-" (lit 10) (lit 4)) (hash)) '(lit 6))
  (check-equal? (eval-expr '(binary-op "*" (lit 6) (lit 7)) (hash)) '(lit 42))
  (check-equal? (eval-expr '(binary-op "/" (lit 10) (lit 4)) (hash)) '(lit 5/2))
  (check-equal? (eval-expr '(binary-op "/" (lit 1) (lit 0)) (hash)) '(lit maybe))
  (check-equal? (eval-expr '(binary-op "+" (lit 1) (lit "x")) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "+" (var "x") (lit 0)) (hash "x" 42)) '(lit 42))
 
  (check-equal? (eval-expr '(binary-op "+" (var "x") (lit 0)) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "-" (var "y") (lit 0)) (hash "y" -15.5)) '(lit -15.5))
 
  (check-equal?
   (eval-expr '(binary-op "-" (binary-op "/" (lit 10) (lit 0)) (lit 0)) (hash))
   '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "-" (var "z") (var "z")) (hash "z" 99)) '(lit 0))
  (check-equal? (eval-expr '(binary-op "-" (var "z") (var "z")) (hash)) '(lit 0))
 
  (check-equal? (eval-expr '(binary-op "-" (lit yes) (lit yes)) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "*" (var "score") (lit 1)) (hash "score" 88.7))
                '(lit 88.7))
 
  (check-equal? (eval-expr '(binary-op "*" (lit maybe) (lit 1)) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "*" (var "total") (lit 0)) (hash "total" 500))
                '(lit 0))
  (check-equal? (eval-expr '(binary-op "*" (var "total") (lit 0)) (hash)) '(lit 0))
 
  (check-equal?
   (eval-expr '(binary-op "-"
                           (binary-op "*" (lit 6) (var "A"))
                           (binary-op "*" (lit 3) (var "A")))
              (hash "A" 10))
   '(lit 30))
 
  (check-equal?
   (eval-expr '(binary-op "-"
                           (binary-op "*" (lit 6) (var "A"))
                           (binary-op "*" (lit 3) (var "A")))
              (hash))
   '(lit maybe))
 

  (check-equal? (eval-expr '(binary-op "and" (lit yes) (lit no)) (hash)) '(lit no))
  (check-equal? (eval-expr '(binary-op "or" (lit yes) (lit no)) (hash)) '(lit yes))
  (check-equal? (eval-expr '(not (lit no)) (hash)) '(lit yes))
 
  (check-equal? (eval-expr '(binary-op "and" (lit no) (lit maybe)) (hash)) '(lit no))
  (check-equal? (eval-expr '(binary-op "or" (lit yes) (lit maybe)) (hash)) '(lit yes))
  (check-equal? (eval-expr '(binary-op "and" (lit maybe) (lit yes)) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "and" (var "unbound_flag") (lit no)) (hash))
                '(lit no))
 
  (check-equal?
   (eval-expr '(binary-op "or" (binary-op "+" (lit 5) (lit "hello")) (lit yes)) (hash))
   '(lit yes))

  (check-equal? (eval-expr '(not (binary-op "/" (lit 10) (lit 0))) (hash)) '(lit maybe))
 
  (check-equal? (eval-expr '(binary-op "<" (var "x") (lit 100)) (hash "x" 50)) '(lit yes))
 
  (check-equal? (eval-expr '(binary-op "==" (lit 50) (lit "fifty")) (hash)) '(lit maybe))
 
  (check-equal?
   (eval-expr '(binary-op "or" (binary-op ">" (var "y") (lit 10)) (lit yes)) (hash))
   '(lit yes))
 
  (check-equal? (eval-expr '(binary-op "~" (lit "this ") (binary-op "~" (lit "and ") (lit "that")))
                            (hash))
                '(lit "this and that"))
  (check-equal? (eval-expr '(binary-op "~" (lit "number ") (lit 5)) (hash)) '(lit maybe))
  (check-equal? (eval-expr '(binary-op "+" (lit "number ") (lit 5)) (hash)) '(lit maybe))
 
  (check-equal?
   (eval-expr '(binary-op "and"
                           (binary-op ">=" (var "score") (lit 75.0))
                           (not (var "flag")))
              (hash "score" 80.0 "flag" 'no))
   '(lit yes))
 
  (check-equal?
   (eval-expr '(binary-op "-"
                           (binary-op "*" (lit 6) (var "A"))
                           (binary-op "*" (lit 3) (var "A")))
              (hash "A" 4))
   '(lit 12)))
 


