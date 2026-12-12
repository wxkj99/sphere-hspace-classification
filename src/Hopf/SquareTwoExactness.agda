{-# OPTIONS --safe #-}
module Hopf.SquareTwoExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; discreteℕ; isSetℕ; injSuc; snotz; znots)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates using (singleton; singleton-miss; boundary-singleton; zeroCoords; boundary-zero)
open import Hopf.RelationGenerationCore using (cell-at; annihL)
open import Hopf.RelationPeak using (Clear)
open import Hopf.RelationDefinitions using (total)
open import Hopf.RelationRows using (Ideal; RowExact)
open import Hopf.SquareOneDerivative using (tag; cast; untag)
open import Hopf.SquareTwoSeries using (Series; space; Xi2; rules; r; s)
import Hopf.SquareTwoContraction as C
import Hopf.SquareTwoAction as Action
open import Hopf.SquareTwoAdem using (ademE)
open import Hopf.SquareTwoCoefficient using (Associative)

private
  single : ∀ n → Op n → Series
  single n x m with discreteℕ n m
  ... | yes p = subst Op p x
  ... | no _ = zeroOp
  single-at : ∀ n x → single n x n ≡ x
  single-at n x with discreteℕ n n
  ... | no bad = E.rec (bad refl)
  ... | yes p = cong (λ q → subst Op q x) (isSetℕ n n p refl) ∙ substRefl {B = Op} x
  single-away : ∀ n x m → ¬ (m ≡ n) → single n x m ≡ zeroOp
  single-away n x m apart with discreteℕ n m
  ... | yes p = E.rec (apart (sym p))
  ... | no _ = refl
  Supported : Series → ℕ → Type
  Supported f n = ∀ m → ¬ (m ≡ n) → f m ≡ zeroOp
  restore : ∀ f n → Supported f n → f ≡ single n (f n)
  restore f n supported = funExt at
    where
    at : ∀ m → f m ≡ single n (f n) m
    at m with discreteℕ n m
    ... | no apart = supported m (λ p → apart (sym p))
    ... | yes p = sym (fromPathP (λ i → f (p i)))
  cast0 : ∀ {m n} (p : m ≡ n) → subst Op p zeroOp ≡ zeroOp
  cast0 p = fromPathP (λ i → zeroOp {p i})
  r-support : ∀ f n → Supported f n → Supported (r f) (suc n)
  r-support f n support zero apart = refl
  r-support f n support (suc m) apart = cong (subst Op (+-comm m 1))
    (cong (_*A Sq 1) (support m (λ p → apart (cong suc p))) ∙ annihL {m} (Sq 1)) ∙ cast0 (+-comm m 1)
  s-support : ∀ f n → Supported f n → Supported (s f) (suc (suc n))
  s-support f n support zero apart = refl
  s-support f n support (suc zero) apart = refl
  s-support f n support (suc (suc m)) apart = cong (subst Op (+-comm m 2))
    (cong (_*A Sq 2) (support m (λ p → apart (cong (λ j → suc (suc j)) p))) ∙ annihL {m} (Sq 2)) ∙ cast0 (+-comm m 2)
  single-r : ∀ n x → r (single n x) ≡ single (suc n) (subst Op (+-comm n 1) (x *A Sq 1))
  single-r n x = restore (r (single n x)) (suc n) (r-support (single n x) n (single-away n x))
    ∙ cong (single (suc n)) (cong (λ z → subst Op (+-comm n 1) (z *A Sq 1)) (single-at n x))
  single-s : ∀ n x → s (single n x) ≡ single (suc (suc n)) (subst Op (+-comm n 2) (x *A Sq 2))
  single-s n x = restore (s (single n x)) (suc (suc n)) (s-support (single n x) n (single-away n x))
    ∙ cong (single (suc (suc n))) (cong (λ z → subst Op (+-comm n 2) (z *A Sq 2)) (single-at n x))

module With (e : Xi2) where
  private module K = C.Contract space (rules e)

  -- Reading the homogeneous component of the series identity returns
  -- an actual coefficient, including the small-degree zero cases.
  homogeneous : ∀ d (x : Op d) (y : Op (suc d))
    → subst Op (+-comm d 2) (x *A Sq 2) ≡ subst Op (+-comm (suc d) 1) (y *A Sq 1)
    → Σ[ v ∈ L 1 d ] (Clear v × (boundary v ≡ x))
  homogeneous d x y path = finish d x (K.H (single d x))
    (sym (single-at d x) ∙ cong (λ f → f d) (K.exact (single d x) (single (suc d) y)
      (single-s d x ∙ cong (single (suc (suc d))) path ∙ sym (single-r (suc d) y))))
    where
    finish : ∀ d (x : Op d) f → x ≡ s f d → Σ[ v ∈ L 1 d ] (Clear v × (boundary v ≡ x))
    finish zero x f p = zeroCoords , (λ _ _ _ _ _ → refl) , boundary-zero 1 0 ∙ sym p
    finish (suc zero) x f p = zeroCoords , (λ _ _ _ _ _ → refl) , boundary-zero 1 1 ∙ sym p
    finish (suc (suc n)) x f p = singleton 1 n (f n) , clear ,
      boundary-singleton 1 n (f n) ≤-refl (+-comm n 2) ∙ sym p
      where
      clear : Clear (singleton {1} {suc (suc n)} 1 n (f n))
      clear l h q t gap = singleton-miss 1 n (f n) l h q t
        (λ eq → znots (injSuc (gap ∙ cong suc (sym eq))))

  right-exact : ∀ k → RowExact k 1
  right-exact k d p x (v , equation) = homogeneous d x y same
    where
    q : suc d + 1 ≡ total k
    q = +-comm (suc d) 1 ∙ sym (+-comm d 2) ∙ p
    y = v 0 ≤-refl (suc d) q
    cell : subst Op q (y *A Sq 1) ≡ subst Op p (x *A Sq 2)
    cell = sym (cell-at v 0 ≤-refl (suc d) q) ∙ equation
    same : subst Op (+-comm d 2) (x *A Sq 2) ≡ subst Op (+-comm (suc d) 1) (y *A Sq 1)
    same = untag (cast (+-comm d 2) (x *A Sq 2) ∙ sym (cast p (x *A Sq 2))
      ∙ cong tag (sym cell) ∙ cast q (y *A Sq 1) ∙ sym (cast (+-comm (suc d) 1) (y *A Sq 1)))

-- All quotient and coefficient calculations are already concrete.
-- This single ordinary algebra law is the remaining construction input.
from-associative : Associative → ∀ k → RowExact k 1
from-associative assoc = With.right-exact (Action.Build.action assoc ademE)
