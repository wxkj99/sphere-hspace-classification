module Hopf.LowValuesEndpointSource where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; predℕ; doubleℕ; _+_; +-assoc)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.DetectorProduct using (product-degree)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.GradedFamily using (map-path)
import Hopf.CriticalEvaluationCore as S
import Hopf.LowValuesProductLift as Lift
import Hopf.SphereSmashCohomology as Sphere
import Hopf.LiftIndependenceCoordinates as Coordinates
import Hopf.LiftIndependenceSuspension as Polynomial

-- The endpoint comparison is made on P smash S^a. Its cohomology is
-- computed by the normalized sphere cup equivalence, independently of
-- the general finite Künneth theorem needed for the universal fibers.
module At (j : ℕ) where
  module Product = Lift.At j
  open Product using (h; a; b; w)
  module C = Sphere.At (S.P , S.baseP 0) a
  open C public using (Domain; domain; quotient)

  positive : 1 ≤ a
  positive = subst (1 ≤_) (sym (double-as-sum h))
    (≤-trans (pow2-positive j) ≤SumLeft)

  module Bottom = C.Degree a b positive (product-degree h h)

  input : S.H b Domain
  input = Bottom.up-in-degree w

  grade : ∀ r → a +' (a + r) ≡ b + r
  grade r = +'≡+ a (a + r) ∙ +-assoc a a r
    ∙ cong (_+ r) (sym (+'≡+ a a) ∙ product-degree h h)

  module Higher (r : ℕ) = C.Degree (a + r) (b + r)
    (≤-trans positive ≤SumLeft) (grade r)

  private
    module P = Polynomial.Polynomial j 0 h (pow2-positive j)

  rank : (η : S.H b Domain) → (η ≡ zeroH b) ⊎ (η ≡ input)
  rank η with P.bottom-rank (Iso.inv Bottom.cohomology-in-degree η)
  ... | inl vanishes = inl (sym (Iso.sec Bottom.cohomology-in-degree η)
    ∙ map-path Bottom.up-in-degree vanishes ∙ Bottom.up-zero)
  ... | inr generator = inr (sym (Iso.sec Bottom.cohomology-in-degree η)
    ∙ map-path Bottom.up-in-degree generator)

  odd : ∀ l → suc l ≤ j
    → (η : S.H (b + suc (doubleℕ (predℕ (pow2 l)))) Domain)
    → η ≡ zeroH (b + suc (doubleℕ (predℕ (pow2 l))))
  odd l bound η = isoInvInjective H.cohomology-in-degree _ _
    (P.odd-vanishes l bound (Iso.inv H.cohomology-in-degree η)
      ∙ sym (P.odd-vanishes l bound (Iso.inv H.cohomology-in-degree
        (zeroH (b + suc (doubleℕ (predℕ (pow2 l))))))))
    where module H = Higher (suc (doubleℕ (predℕ (pow2 l))))

  independent = Coordinates.Test.independent j b Domain input rank odd
