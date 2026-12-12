{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeBoundaryFormula where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
  using (isHomogeneous; isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedFiberSquareProjection as Projection
import Hopf.StableRecognitionFiberPasting as Pasting
import Hopf.StableRecognitionFiberCollapseNormalization as Collapse
import Hopf.StableRecognitionRelativeTargetBoundary as Boundary
import Hopf.StableRecognitionPointedLoopNormalization as Normalize

module TargetProjection {C₁ C₀ : Pointed₀} (s : C₁ →∙ C₀) where
  module T = Square.Target s
  module C = Collapse.Contractible (fiber∙ (idfun∙ C₁)) (fiber∙ s)
    T.T.row-map T.identity-fiber-contractible

  identity-contract : (z : typ (fiber∙ (idfun∙ C₁)))
    → z ≡ pt (fiber∙ (idfun∙ C₁))
  identity-contract (x , p) i = p i , λ j → p (i ∨ j)

  point-correction : pt C₁ ≡ pt C₁
  point-correction = cong fst (snd T.T.row-map)

  point-normalization : point-correction ≡ refl
  point-normalization = Projection.On.row-point-first T.square

  projection : Ω (fiber∙ s) →∙ Ω C₁
  projection = cong fst , refl

  projection-is-loop : Ω→ {A = fiber∙ s} {B = C₁} (fst , refl) ≡ projection
  projection-is-loop = →∙Homogeneous≡ (isHomogeneousPath (typ C₁) refl)
    (funExt λ p → sym (rUnit (cong fst p)))

  action-first : (x : typ C₁) (p : x ≡ pt C₁)
    → cong fst (Pasting.action T.T.row-map (identity-contract (x , p)))
      ≡ p ∙ point-correction
  action-first x p = cong-∙ fst _ _

  -- The exact collapse equivalence gives a negative left endpoint
  -- followed by the supplied right endpoint.  Its finite basepoint
  -- correction is displayed until separately normalized.
  corrected : (x : typ C₁) (p : x ≡ pt C₁)
    (q : fst T.T.row-map (x , p) ≡ pt (fiber∙ s))
    → cong fst (fst (≃∙map T.total-fiber-equivalence) ((x , p) , q))
      ≡ sym (p ∙ point-correction) ∙ cong fst q
  corrected x p q = cong (cong fst)
      (C.collapse-value (x , p) q (identity-contract (x , p)))
    ∙ cong-∙ fst (sym (Pasting.action T.T.row-map (identity-contract (x , p)))) q
    ∙ cong (λ h → sym h ∙ cong fst q) (action-first x p)

  projected-collapse : (x : typ C₁) (p : x ≡ pt C₁)
    (q : fst T.T.row-map (x , p) ≡ pt (fiber∙ s))
    → cong fst (fst (≃∙map T.total-fiber-equivalence) ((x , p) , q))
      ≡ sym p ∙ cong fst q
  projected-collapse x p q = corrected x p q
    ∙ cong (λ h → sym h ∙ cong fst q)
      (cong (p ∙_) point-normalization ∙ sym (rUnit p))

module Faces {U V W T C₁ C₀ : Pointed₀}
  (av : U →∙ V) (bh : U →∙ W) (α : V →∙ T) (β : W →∙ T)
  (μ₁₀ : V →∙ C₁) (μ₀₁ : W →∙ C₁) (μ₀₀ : T →∙ C₀)
  (s : C₁ →∙ C₀) (δ : α ∘∙ av ≡ β ∘∙ bh)
  (e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α)
  (e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β) where
  module B = Boundary.Faces av bh α β μ₁₀ μ₀₁ μ₀₀ s δ e₁₀ e₀₁

  module Completed (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh)
    (cube : cong (λ f → s ∘∙ f) H ≡ B.F.bottom)
    (homogeneous : isHomogeneous (fiber∙ s)) where
    module C = B.Completed H cube homogeneous
    module R = C.R
    module P = TargetProjection s

    normalized-relative : C.Face → R.Source.total-fiber →∙ Ω (fiber∙ s)
    normalized-relative face = ≃∙map R.Target.total-fiber-equivalence ∘∙ C.normalized-total face

    corrected-boundary : (face : C.Face)
      (z : typ U) (p : fst av z ≡ pt V)
      (q : fst R.Source.row-map (z , p) ≡ pt (fiber∙ β))
      → cong fst (fst (normalized-relative face) ((z , p) , q))
        ≡ sym (Pasting.action μ₁₀ p ∙ P.point-correction)
          ∙ ((λ i → fst (H i) z)
            ∙ (cong (fst μ₀₁) (cong fst q) ∙ C.lower-point))
    corrected-boundary face z p q = P.corrected
        (fst μ₁₀ (fst av z)) (Pasting.action μ₁₀ p)
        (snd (fst (C.normalized-total face) ((z , p) , q)))
      ∙ cong (sym (Pasting.action μ₁₀ p ∙ P.point-correction) ∙_)
        (C.first-boundary face z p q)

    lower-point-normalization : C.lower-point ≡ snd μ₀₁
    lower-point-normalization = Projection.On.row-point-first R.lower-square

    -- Fully normalized three-piece boundary of the ACTUAL target
    -- construction.  Both finite basepoint corrections are calibrated.
    -- This is still a path formula; sphere/loop degree signs and the
    -- source's two nullhomotopy formulas are separate subsequent lemmas.
    boundary : (face : C.Face)
      (z : typ U) (p : fst av z ≡ pt V)
      (q : fst R.Source.row-map (z , p) ≡ pt (fiber∙ β))
      → cong fst (fst (normalized-relative face) ((z , p) , q))
        ≡ sym (Pasting.action μ₁₀ p)
          ∙ ((λ i → fst (H i) z) ∙ Pasting.action μ₀₁ (cong fst q))
    boundary face z p q = corrected-boundary face z p q
      ∙ cong₂ _∙_
        (cong sym (cong (Pasting.action μ₁₀ p ∙_) P.point-normalization
          ∙ sym (rUnit (Pasting.action μ₁₀ p))))
        (cong ((λ i → fst (H i) z) ∙_)
          (cong (cong (fst μ₀₁) (cong fst q) ∙_) lower-point-normalization))

    raw-boundary : typ R.Source.total-fiber → typ (Ω C₁)
    raw-boundary ((z , p) , q) = sym (Pasting.action μ₁₀ p)
      ∙ ((λ i → fst (H i) z) ∙ Pasting.action μ₀₁ (cong fst q))

    module Normal = Normalize.At R.Source.total-fiber C₁ raw-boundary

    boundary-map : R.Source.total-fiber →∙ Ω C₁
    boundary-map = Normal.normalized

    boundary-map-normalization : (face : C.Face)
      → P.projection ∘∙ normalized-relative face ≡ boundary-map
    boundary-map-normalization face = Normal.normalize
      (P.projection ∘∙ normalized-relative face)
      (funExt λ { ((z , p) , q) → boundary face z p q })
