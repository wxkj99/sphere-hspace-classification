module Hopf.CriticalColumn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ)
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Hopf.AdemPresentation using (Op; Sq; _+A_; _*A_; zeroOp)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull; act-add; act-mul)
import Hopf.PrimaryFiber as S

private
  align : ∀ m a b → (m + b) + a ≡ m + (a + b)
  align m a b = sym (+-assoc m b a) ∙ cong (m +_) (+-comm b a)

module At (Index : Type) (weight : Index → ℕ) (m : ℕ) where
  Column : Pointed₀
  Column = ((i : Index) → S.K (m + weight i)) , (λ i → 0ₖ (m + weight i))
  primary : EM∙ ℤ/2 m →∙ Column
  primary .fst x i = S.s (weight i) m .fst x
  primary .snd t i = S.s (weight i) m .snd t

  data Row : ℕ → Type where
    coordinate : (i : Index) → Row (weight i)
    scale : ∀ {a b} → Op a → Row b → Row (a + b)
    add : ∀ {n} → Row n → Row n → Row n
    nil : ∀ {n} → Row n

  boundary : ∀ {n} → Row n → Op n
  boundary (coordinate i) = Sq (weight i)
  boundary (scale a row) = a *A boundary row
  boundary (add x y) = boundary x +A boundary y
  boundary nil = zeroOp

  eval : ∀ {n} → Row n → S.H (m + n) (typ Column)
  eval (coordinate i) = ST.∣ (λ b → b i) ∣₂
  eval (scale {a} {b} op row) = subst (λ n → S.H n (typ Column)) (align m a b)
    (S.act (m + b) a op (eval row))
  eval (add {n} x y) = plusH (m + n) (eval x) (eval y)
  eval (nil {n}) = zeroH (m + n)

  eval-pull : ∀ {n} (row : Row n) → S.pull (m + n) (fst primary) (eval row) ≡ S.rho m n (boundary row)
  eval-pull (coordinate i) = refl
  eval-pull (scale {a} {b} op row) = sym (substCommSlice (λ n → S.H n (typ Column))
      (λ n → S.H n (S.K m)) (λ n → S.pull n (fst primary)) (align m a b)
      (S.act (m + b) a op (eval row)))
    ∙ cong (subst (λ n → S.H n (S.K m)) (align m a b))
      (sym (act-pull (m + b) a op (fst primary) (eval row))
        ∙ cong (S.act (m + b) a op) (eval-pull row))
    ∙ sym (act-mul m a b op (boundary row) (S.ι m))
  eval-pull (add {n} x y) = sym (pull-plus (m + n) (fst primary) (eval x) (eval y))
    ∙ cong₂ (plusH (m + n)) (eval-pull x) (eval-pull y)
    ∙ sym (act-add m n (boundary x) (boundary y) (S.ι m))
  eval-pull nil = refl
