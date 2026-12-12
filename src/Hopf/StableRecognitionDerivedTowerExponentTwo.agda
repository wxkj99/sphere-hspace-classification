{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedTowerExponentTwo where

-- All actual E terms (and only E terms) have exponent two. In-range E₂
-- is the normalized dependent coefficient cohomology; outside that
-- range it is genuinely contractible. No fiber basis or trivialization
-- of the coefficient family is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Module
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.AdemRows using (doubleH)
import Hopf.StableRecognitionCohomologyExponentTwo as Cohomology
import Hopf.StableRecognitionDerivedExponentTwo as Exponent
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedTowerVanishing as Vanishing
import Hopf.StableRecognitionMappingCoefficients as Mapping

module Normalized (B : Type) (F : B → Type) (j p q : ℕ) where
  module N = Pages.Normalized B F j p q
  module C = Cohomology.Dependent B (λ b → E.coHomGr q ℤ/2 (F b)) (λ b → doubleH q)

  characteristic : Exponent.ExponentTwo (N.S.E zero N.a j)
  characteristic = Cohomology.along-group-iso
    {G = LeftModule→AbGroup (N.S.E zero N.a j)}
    {H = N.L.LocalCohomologyGroup} N.E₂-coordinates (C.local-double p)

private
  position-shape : (k p : ℕ) → suc (suc (suc (k + p))) ≡ p + suc (suc (suc k))
  position-shape k p = solveℕ!

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module P = Pages.Sections B F M
  module V = Vanishing.Sections B F M

  initial : (a k : ℕ) → Exponent.ExponentTwo (P.E zero a k)
  initial a k = decide (Dichotomyℕ (suc (suc (suc k))) a) (Dichotomyℕ a M)
    where
    decide : ((suc (suc (suc k))) ≤ a) ⊎ (a < suc (suc (suc k)))
      → ((a ≤ M) ⊎ (M < a)) → Exponent.ExponentTwo (P.E zero a k)
    decide (inr below) _ = Exponent.from-contractible (P.E zero a k)
      (V.below-column zero a k (pred-≤-pred below))
    decide (inl _) (inr above) = Exponent.from-contractible (P.E zero a k)
      (V.above-height zero a k above)
    decide (inl (p , position)) (inl (q , degree)) =
      subst2 (λ m b → Exponent.ExponentTwo (Pages.Sections.E B F m zero b k))
        target-height target-stage (Normalized.characteristic B F k p q)
      where
      target-stage : suc (suc (suc (k + p))) ≡ a
      target-stage = position-shape k p ∙ position

      target-height : Mapping.height (suc (suc (suc (k + p)))) q ≡ M
      target-height = Mapping.height-sum (suc (suc (suc (k + p)))) q
        ∙ cong (_+ q) target-stage ∙ +-comm a q ∙ degree

  module Inherit = Exponent.Pages P.initial initial

  all-pages : (s a k : ℕ) → Exponent.ExponentTwo (P.E s a k)
  all-pages = Inherit.all-pages
