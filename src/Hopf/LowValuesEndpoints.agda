{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesEndpoints where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.Dimensions using (pow2)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.GradedFamily using (map-path)
open import Hopf.SmashCohomology using (restriction-injective)
open import Hopf.LowFiberConnectivity using (fiber-connected)
open import Hopf.FiberComparison using (lower-connectivity)
import Hopf.LowValuesProduct as Product
import Hopf.LowValuesProductExpansion as Expansion
import Hopf.LowValuesProductLift as Lift
import Hopf.LowValuesEndpointSource as Source
import Hopf.LowValuesEndpointExtraction as Extraction
import Hopf.LowValuesEndpointMaps as Maps
import Hopf.SphereFiberLift as Sphere
import Hopf.CriticalEvaluationCore as S

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module U = Expansion.Row j e positive short
  module R = Product.Row j e positive short
  module L = Lift.At j
  module C = Source.At j
  module H = C.Higher e
  module I = Sphere.At j L.a C.positive
  open L using (a; b)
  n = b + e

  private
    low : e < pow2 (suc j)
    low = ≤-trans ≤-sucℕ short
    stable : e < b
    stable = ≤-trans low (subst (pow2 (suc j) ≤_)
      (sym (double-as-sum (pow2 (suc j)))) ≤SumLeft)

    merely-based : (f : L.Lower) → PT.∥ f .fst (S.baseP 0) ≡ S.f₀ j a ∥₁
    merely-based f = Iso.inv Tr.propTruncTrunc1Iso
      (isConnectedPath 1
        (lower-connectivity (suc-≤-suc C.positive) (fiber-connected j a)) _ _ .fst)

  module Compare (T : L.UniversalLift) (ν : S.H n (S.F j b))
    (p : U.ExpansionFor T ν) (f : L.Lower)
    (point : f .fst (S.baseP 0) ≡ S.f₀ j a) (g : I.Lift) where
    module M = Maps.At.Pair j T f point g
    module X = Extraction.Row.Evaluate j e positive short f g
    r = p .fst
    α : S.H (a + e) S.P
    α = S.pull (a + e) (f .fst) (U.Shape.left r)
    β : S.H (a + e) S.P
    β = S.pull (a + e) (f .fst) (U.Shape.right r)

    opaque
      external-equal : H.external-in-degree α ≡ H.external-in-degree β
      external-equal = sym (X.extract-left r)
        ∙ map-path (S.pull n X.left) (sym (p .snd))
        ∙ sym (M.left-restriction n ν)
        ∙ map-path (S.pull n C.quotient)
          (C.independent e positive stable low ν M.left M.right M.left-covers M.right-covers)
        ∙ M.right-restriction n ν
        ∙ map-path (S.pull n X.right) (p .snd)
        ∙ X.extract-right r

      equal : α ≡ β
      equal = isoFunInjective H.cohomology-in-degree α β
        (restriction-injective (S.P , S.baseP 0) (S₊∙ a) n _ _
          (H.restriction-in-degree α ∙ external-equal ∙ sym (H.restriction-in-degree β)))

    endpoint : U.EndpointFor f r
    endpoint = record { common = α ; left = R.nil ; right = R.nil } ,
      sym (E.rUnitₕ (a + e) α) , (sym equal ∙ sym (E.rUnitₕ (a + e) α))

  -- Equality of the tested endpoints is enough. Sphere cup fixes the
  -- normalization and the source cohomology makes all lift choices
  -- irrelevant, so this proof needs neither C nor the induction V_j.
  endpoints : U.Endpoints
  endpoints T ν p f = PT.rec PT.squash₁
    (λ point → PT.map (Compare.endpoint T ν p f point) I.pointed)
    (merely-based f)
