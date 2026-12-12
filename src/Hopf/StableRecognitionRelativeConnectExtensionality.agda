{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeConnectExtensionality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; SmashAdjIso; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
  using (isConnected; isConnectedPoint; module elim)
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary

-- In the specified connected/truncated range, a map on the relative
-- fiber is determined by its entire connecting-input map.  This is
-- an injectivity result for spaces of pointed maps, not for pi groups.
module At (A : Pointed₀) (B : Type) (f : typ A → B) (Y Z : Pointed₀)
  (n : ℕ) (connected : isConnected (suc n) (typ A))
  (truncated : isOfHLevel n (Y →∙ Ω Z)) where

  module F = Boundary.Strict (typ A) B (pt A) f

  private
    point : Unit → typ A
    point _ = pt A

    Family : typ A → Type
    Family a = (f a ≡ f (pt A)) → Y →∙ Ω Z

    restrict : Iso ((a : typ A) → Family a) (Unit → Family (pt A))
    restrict = elim.isIsoPrecompose point n
      (λ a → Family a , isOfHLevelΠ n (λ _ → truncated))
      (isConnectedPoint n connected (pt A))

    as-family : (fiber∙ F.arrow ⋀∙ Y →∙ Ω Z) → (a : typ A) → Family a
    as-family h a p = fst (Iso.fun SmashAdjIso h) (a , p)

  maps : (h k : fiber∙ F.arrow ⋀∙ Y →∙ Ω Z)
    → h ∘∙ (F.simple ⋀→∙ idfun∙ Y) ≡ k ∘∙ (F.simple ⋀→∙ idfun∙ Y)
    → h ≡ k
  maps h k input = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x y →
    cong (λ family → fst (family (fst x) (snd x)) y) family-path
    where
    at-point : Iso.fun restrict (as-family h) ≡ Iso.fun restrict (as-family k)
    at-point = funExt λ _ → funExt λ p →
      →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ y → cong (λ h → fst h (inr (p , y))) input)

    family-path : as-family h ≡ as-family k
    family-path = isoFunInjective restrict _ _ at-point
