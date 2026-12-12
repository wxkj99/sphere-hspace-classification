{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeChosenBoundaryFormula where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionRelativeBoundaryFormula as Formula
import Hopf.StableRecognitionFiberPasting as Pasting

-- Only the projection of the CHOSEN row homotopy is needed by the
-- connecting-boundary calculation.  A complete replacement point face
-- is not required.  The actual instance must supply this explicit β.
module Faces {U V W T C₁ C₀ : Pointed₀}
  (av : U →∙ V) (bh : U →∙ W) (α : V →∙ T) (β : W →∙ T)
  (μ₁₀ : V →∙ C₁) (μ₀₁ : W →∙ C₁) (μ₀₀ : T →∙ C₀)
  (s : C₁ →∙ C₀) (δ : α ∘∙ av ≡ β ∘∙ bh)
  (e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α)
  (e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β) where
  private
    module F = Formula.Faces av bh α β μ₁₀ μ₀₁ μ₀₀ s δ e₁₀ e₀₁

  module Completed (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh)
    (cube : cong (λ f → s ∘∙ f) H ≡ F.B.F.bottom)
    (homogeneous : isHomogeneous (fiber∙ s)) where
    module B = F.Completed H cube homogeneous
    module R = B.R
    module P = B.P

    FirstProjection : Type
    FirstProjection = (z : typ U) (p : fst av z ≡ pt V)
      → cong fst (λ i → fst (R.row-square i) (z , p))
        ≡ (λ i → fst (H i) z)

    module WithProjection (first : FirstProjection) where
      boundary : (z : typ U) (p : fst av z ≡ pt V)
        (q : fst R.Source.row-map (z , p) ≡ pt (fiber∙ β))
        → cong fst (fst R.relative-target ((z , p) , q))
          ≡ sym (Pasting.action μ₁₀ p)
            ∙ ((λ i → fst (H i) z) ∙ Pasting.action μ₀₁ (cong fst q))
      boundary z p q = P.projected-collapse
          (fst μ₁₀ (fst av z)) (Pasting.action μ₁₀ p)
          (snd (fst R.Total.map ((z , p) , q)))
        ∙ cong (sym (Pasting.action μ₁₀ p) ∙_)
          (cong-∙ fst (λ i → fst (R.row-square i) (z , p))
            (cong (fst R.lower-map) q ∙ snd R.lower-map)
           ∙ cong₂ _∙_ (first z p)
             (cong-∙ fst (cong (fst R.lower-map) q) (snd R.lower-map)
              ∙ cong (cong (fst μ₀₁) (cong fst q) ∙_) B.lower-point-normalization))

      actual-projection : R.Source.total-fiber →∙ Ω C₁
      actual-projection = Ω→ {A = fiber∙ s} {B = C₁} (fst , refl) ∘∙ R.relative-target

      pointed-boundary : actual-projection ≡ B.boundary-map
      pointed-boundary = cong (_∘∙ R.relative-target) P.projection-is-loop
        ∙ B.Normal.normalize (P.projection ∘∙ R.relative-target)
          (funExt λ { ((z , p) , q) → boundary z p q })
