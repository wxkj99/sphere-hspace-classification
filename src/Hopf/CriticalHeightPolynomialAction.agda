{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightPolynomialAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; if_then_else_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
import Cubical.HITs.SetTruncation as ST
open import Hopf.AdemPresentation using (Op; Sq; zeroOp; _+A_; _*A_)
open import Hopf.Dimensions using (pow2)
open import Hopf.ActionLaws using (zeroH; plusH; act-add; act-mul; act-zero)
open import Hopf.LoopingAction using (Gr; tag; tag-cast; untag)
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.SquareStability using (sqClass)
import Hopf.PrimaryFiber as S
import Hopf.CriticalHeightPolynomialLinear as Linear

run : ∀ {X : Type} {q} → Op q → Gr X → Gr X
run {q = q} a (m , x) = tag (m + q) (S.act m q a x)

scaleH : ∀ {X : Type} n → Bool → S.H n X → S.H n X
scaleH n b y = if b then y else zeroH n

scaled : ∀ {X : Type} → Bool → Gr X → Gr X
scaled b (n , y) = tag n (scaleH n b y)

zero : ∀ {X : Type} → ℕ → Gr X
zero n = tag n (zeroH n)

zero-path : ∀ {X : Type} {m n} → m ≡ n → zero {X} m ≡ zero n
zero-path p i = zero (p i)

opaque
  run-cast : ∀ {X : Type} {r q} (p : r ≡ q) (a : Op r) (x : Gr X)
    → run (subst Op p a) x ≡ run a x
  run-cast {r = r} p a x = J (λ q p → run (subst Op p a) x ≡ run a x)
    (cong (λ b → run b x) (substRefl {B = Op} a)) p

opaque
  run-mul : ∀ {X : Type} {r q} (a : Op r) (b : Op q) (x : Gr X)
    → run (a *A b) x ≡ run a (run b x)
  run-mul {r = r} {q = q} a b (m , x) = cong (tag (m + (r + q))) (act-mul m r q a b x)
    ∙ tag-cast (sym (+-assoc m q r) ∙ cong (m +_) (+-comm q r)) (S.act (m + q) r a (S.act m q b x))

opaque
  run-unit : ∀ {X : Type} (x : Gr X) → run (Sq 0) x ≡ x
  run-unit (m , x) = sym (tag-cast (+-zero m) (S.act m 0 (Sq 0) x))
    ∙ cong (tag m) (sq-unit m x)

opaque
  run-zero : ∀ {X : Type} {q} (a : Op q) n → run a (zero {X} n) ≡ zero (n + q)
  run-zero {q = q} a n = cong (tag (n + q)) (act-zero n q a)

opaque
  killed-product : ∀ {X : Type} m r d q n (p : d + r ≡ q)
    (degree : m + q ≡ n) (a : Op d) (x : S.H m X)
    → sqClass m r x ≡ zeroH (m + r)
    → run (subst Op p (a *A Sq r)) (tag m x) ≡ zero n
  killed-product m r d q n p degree a x killed = first
    ∙ cong (run a) (cong (tag (m + r)) killed)
    ∙ run-zero a (m + r)
    ∙ zero-path (sym (cong fst first) ∙ degree)
    where
    first : run (subst Op p (a *A Sq r)) (tag m x) ≡ run a (run (Sq r) (tag m x))
    first = run-cast p (a *A Sq r) (tag m x) ∙ run-mul a (Sq r) (tag m x)

private
  scalar-plus : ∀ {X : Type} n (a b : Bool) (y : S.H n X)
    → scaleH n (a ⊕ b) y ≡ plusH n (scaleH n a y) (scaleH n b y)
  scalar-plus n false false y = sym (Coh.lUnitₕ n {G = ℤ/2} (zeroH n))
  scalar-plus n false true y = sym (Coh.lUnitₕ n {G = ℤ/2} y)
  scalar-plus n true false y = sym (Coh.rUnitₕ n {G = ℤ/2} y)
  scalar-plus n true true y = sym (Coh.+ₕ≡id-ℤ/2 n y)

-- A graded interface keeps every arithmetic cast explicit while the
-- finite dyadic expansion itself takes place in one cohomology group.
module Compare {X : Type} (j m q n : ℕ) (degree : m + q ≡ n)
  (x : S.H m X) (y : S.H n X) (bit : Op q → Bool)
  (bit-zero : bit zeroOp ≡ false)
  (bit-add : ∀ a b → bit (a +A b) ≡ bit a ⊕ bit b) where

  Result : Op q → Type
  Result a = run a (tag m x) ≡ scaled (bit a) (tag n y)

  Rows : Type
  Rows = ∀ l → l ≤ j → ∀ d → (p : d + pow2 l ≡ q) → (a : Op d)
    → Result (subst Op p (a *A Sq (pow2 l)))

  private
    target : S.H (m + q) X
    target = subst (λ n → S.H n X) (sym degree) y
    target-path : tag (m + q) target ≡ tag n y
    target-path = tag-cast (sym degree) y
    f : Op q → S.H (m + q) X
    f a = S.act m q a x
    g : Op q → S.H (m + q) X
    g a = scaleH (m + q) (bit a) target
    g-zero : g zeroOp ≡ zeroH (m + q)
    g-zero = cong (λ b → scaleH (m + q) b target) bit-zero
    g-add : ∀ a b → g (a +A b) ≡ plusH (m + q) (g a) (g b)
    g-add a b = cong (λ b → scaleH (m + q) b target) (bit-add a b)
      ∙ scalar-plus (m + q) (bit a) (bit b) target
    module C = Linear.Compare j q (S.H (m + q) X) ST.squash₂
      (zeroH (m + q)) (plusH (m + q)) f g refl g-zero
      (λ a b → act-add m q a b x) g-add

  all : 0 < q → q < pow2 (Cubical.Data.Nat.suc j) → Rows → ∀ a → Result a
  all positive short rows a = cong (tag (m + q))
      (C.all positive short (λ l le d p a → untag (m + q)
        (rows l le d p a ∙ sym (cong (scaled (bit (subst Op p (a *A Sq (pow2 l))))) target-path))) a)
    ∙ cong (scaled (bit a)) target-path
