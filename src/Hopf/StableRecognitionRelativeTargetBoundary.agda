{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeTargetBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.GroupoidLaws using (lUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberRows as Rows
import Hopf.StableRecognitionRelativePairingTarget as Relative

module Faces {U V W T C₁ C₀ : Pointed₀}
  (av : U →∙ V) (bh : U →∙ W) (α : V →∙ T) (β : W →∙ T)
  (μ₁₀ : V →∙ C₁) (μ₀₁ : W →∙ C₁) (μ₀₀ : T →∙ C₀)
  (s : C₁ →∙ C₀) (δ : α ∘∙ av ≡ β ∘∙ bh)
  (e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α)
  (e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β) where
  module F = Relative.Faces av bh α β μ₁₀ μ₀₁ μ₀₀ s δ e₁₀ e₀₁

  module Completed (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh)
    (cube : cong (λ f → s ∘∙ f) H ≡ F.bottom)
    (homogeneous : isHomogeneous (fiber∙ s)) where
    module R = F.Completed H cube homogeneous

    ordinary : fst (R.Target.T.row-map ∘∙ R.upper)
      ≡ fst (R.lower-map ∘∙ R.Source.row-map)
    ordinary = funExt λ { (z , p) → R.row-value z p }

    Face : Type
    Face = PathP (λ i → ordinary i (pt (fiber∙ av)) ≡ pt (fiber∙ s))
      (snd (R.Target.T.row-map ∘∙ R.upper))
      (snd (R.lower-map ∘∙ R.Source.row-map))

    normalized-total : Face → R.Source.total-fiber →∙ R.Target.T.total-fiber
    normalized-total face = Rows.RowMap.map F.source R.Target.square
      R.upper R.lower-map (ΣPathP (ordinary , face))

    row-value-first : (z : typ U) (p : fst av z ≡ pt V)
      → cong fst (R.row-value z p) ≡ (λ i → fst (H i) z)
    row-value-first z p = cong-∙ fst _ _ ∙ sym (lUnit _)

    lower-point : fst μ₀₁ (pt W) ≡ pt C₁
    lower-point = cong fst (snd R.lower-map)

    -- This is an equality of actual paths in C₁.  The three pieces are
    -- the specified upper H, the right input boundary, and the actual
    -- lower pointed-map correction.  No exponent-two simplification or
    -- choice of orientation has been made.
    first-boundary : (face : Face)
      (z : typ U) (p : fst av z ≡ pt V)
      (q : fst R.Source.row-map (z , p) ≡ pt (fiber∙ β))
      → cong fst (snd (fst (normalized-total face) ((z , p) , q)))
        ≡ (λ i → fst (H i) z)
          ∙ (cong (fst μ₀₁) (cong fst q) ∙ lower-point)
    first-boundary face z p q = cong-∙ fst _ _
      ∙ cong₂ _∙_ (row-value-first z p) (cong-∙ fst _ _)
