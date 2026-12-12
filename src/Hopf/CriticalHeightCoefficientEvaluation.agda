{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightCoefficientEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; _+_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Hopf.CycleModule using (NormalizedFamily)
open import Hopf.ActionLaws using (zeroH; plusH)
import Hopf.PrimaryFiber as S
import Hopf.SquareTwoTotal as A
import Hopf.CriticalHeightMap as Height
import Hopf.HeightCycleExpansion as Coordinates
import Hopf.CriticalHeightAlgebra as Algebra
import Hopf.CriticalHeightCoefficientTotal as Total
import Hopf.CriticalHeightCoefficientLinear as Linear

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) (m : ℕ) where
  module M = Height.At j large Z m
  module C = Coordinates.At j large Z
  module H = Total.On (typ M.Column)
  module L = Linear.At {X = typ M.Column} j m fst
  open M using (eval)
  open C.M using (Target; old; star; sum; scale; nil; h₂)

  private
    starDegree = M.h + h₂
    starClass : S.H (m + starDegree) (typ M.Column)
    starClass = eval star
    starEvaluation : A.Total → H.Total
    starEvaluation = H.evaluate (m + starDegree) starClass
    previous : ∀ {n} → Target n → H.Total
    previous {n} v = H.embed (eval (old (C.oldPart v)))

    -- The coefficient map is genuinely A-linear, as established for the
    -- actual βClass coordinate sum. No quotient of Target is assumed.
    split : ∀ {n} (v : Target n)
      → H.embed (eval v) ≡ previous v H.⊞ starEvaluation (C.starOf v)
    split (old v) = sym (H.runit (H.embed (eval (old v))))
    split star = sym (cong₂ H._⊞_ (L.zero-value starDegree)
        (H.evaluate-unit (m + starDegree) starClass) ∙ H.unit (H.embed starClass))
    split {n} (sum v w) = H.embed-add (m + n) (eval v) (eval w)
      ∙ cong₂ H._⊞_ (split v) (split w)
      ∙ H.shuffle (previous v) (starEvaluation (C.starOf v)) (previous w) (starEvaluation (C.starOf w))
      ∙ cong₂ H._⊞_ (sym (L.plus-value (C.oldPart v) (C.oldPart w))) refl
    split (scale {d} {n} a v) = H.embed-cast
        (sym (+-assoc m n d) ∙ cong (m +_) (+-comm n d)) (S.act (m + n) d a (eval v))
      ∙ cong (H.apply a) (split v)
      ∙ cong₂ H._⊞_ (sym (L.scale-value a (C.oldPart v)))
        (sym (H.evaluate-product (m + starDegree) starClass a (C.starOf v)))
    split {n} nil = H.embed-zero (m + n)
      ∙ sym (cong (H._⊞ H.z) (L.zero-value n) ∙ H.unit H.z)

  opaque
    remove-star : ∀ {n} (v : Target n) → C.starOf v ≡ A.z
      → eval v ≡ eval (old (C.oldPart v))
    remove-star v vanishes = H.injective
      (split v ∙ cong (previous v H.⊞_) (cong starEvaluation vanishes) ∙ H.runit (previous v))

  -- The chosen algebraic expression already supplies both the vanishing
  -- exceptional coefficient and the actual old cycle's boundary proof.
  module E = Algebra.At j large Z

  opaque
    expression : eval E.Zexpr ≡ eval (old (fst E.Zprime))
    expression = remove-star E.Zexpr E.star-vanishes
