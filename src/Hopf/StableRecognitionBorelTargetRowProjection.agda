{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelTargetRowProjection where

-- The actual row-square is chosen by homogeneity, which need not
-- preserve the supplied underlying homotopy.  Its first projection is
-- nevertheless the specified H: prove this at the actual basepoint,
-- then use connected/truncated row-path extensionality. No Face is
-- selected and no mere equality is eliminated into an untruncated type.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.FunExt using (funExt∙⁻)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Homotopy.Connected using (isConnected)
import Hopf.StableRecognitionFiberPasting as Pasting
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionRelativeTargetBoundary as Boundary
import Hopf.StableRecognitionBorelProjectedPathExt as Extension

module Faces {U V W T C₁ C₀ : Pointed₀}
  (av : U →∙ V) (bh : U →∙ W) (α : V →∙ T) (β : W →∙ T)
  (μ₁₀ : V →∙ C₁) (μ₀₁ : W →∙ C₁) (μ₀₀ : T →∙ C₀)
  (s : C₁ →∙ C₀) (δ : α ∘∙ av ≡ β ∘∙ bh)
  (e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α)
  (e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β) where
  private
    module B = Boundary.Faces av bh α β μ₁₀ μ₀₁ μ₀₀ s δ e₁₀ e₀₁

  module Completed (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh)
    (cube : cong (λ f → s ∘∙ f) H ≡ B.F.bottom)
    (homogeneous : isHomogeneous (fiber∙ s)) where
    private
      module C = B.Completed H cube homogeneous
      module R = C.R

      identity-path : (x : typ C₁) (p : x ≡ pt C₁)
        → Path (typ (fiber∙ (idfun∙ C₁))) (x , p) (pt C₁ , refl)
      identity-path x p i = p i , λ j → p (i ∨ j)

      upper-point : cong fst (snd R.upper) ≡ Pasting.action μ₁₀ (snd av)
      upper-point = cong (cong fst)
        (isProp→isSet (isContr→isProp R.Target.identity-fiber-contractible) _ _
          (snd R.upper) (identity-path _ (Pasting.action μ₁₀ (snd av))))

      left-point : cong fst (snd (R.Target.T.row-map ∘∙ R.upper))
        ≡ snd (μ₁₀ ∘∙ av)
      left-point = cong-∙ fst (cong (fst R.Target.T.row-map) (snd R.upper)) (snd R.Target.T.row-map)
        ∙ cong₂ _∙_ upper-point (Projection.On.row-point-first R.Target.square)
        ∙ sym (rUnit (Pasting.action μ₁₀ (snd av)))

      right-point : cong fst (snd (R.lower-map ∘∙ R.Source.row-map))
        ≡ snd (μ₀₁ ∘∙ bh)
      right-point = cong-∙ fst (cong (fst R.lower-map) (snd R.Source.row-map)) (snd R.lower-map)
        ∙ cong₂ _∙_
          (cong (cong (fst μ₀₁)) (Projection.On.row-point-first B.F.source))
          (Projection.On.row-point-first R.lower-square)

    -- This exact basepoint equality uses the point component of the
    -- original H.  It is stronger than mere connectedness of the target.
    first-at-point : cong fst
        (λ i → fst (R.row-square i) (pt (fiber∙ av)))
      ≡ (λ i → fst (H i) (pt U))
    first-at-point = cong (cong fst) (snd (funExt∙⁻ R.row-square))
      ∙ cong-∙ fst (snd (R.Target.T.row-map ∘∙ R.upper))
          (sym (snd (R.lower-map ∘∙ R.Source.row-map)))
      ∙ cong₂ _∙_ left-point (cong sym right-point)
      ∙ sym (snd (funExt∙⁻ H))

    module WithBounds (n : ℕ)
      (connected : isConnected n (typ (fiber∙ av)))
      (truncated : isOfHLevel n (typ (fiber∙ s))) where
      private
        module E = Extension.At (fiber∙ av) (typ (fiber∙ s)) n connected truncated

      first : (z : typ U) (p : fst av z ≡ pt V)
        → cong fst (λ i → fst (R.row-square i) (z , p))
          ≡ (λ i → fst (H i) z)
      first z p = E.Projection.from-point (typ C₁) fst
        (cong fst R.row-square) C.ordinary
        (first-at-point ∙ sym (C.row-value-first (pt U) (snd av))) (z , p)
        ∙ C.row-value-first z p
