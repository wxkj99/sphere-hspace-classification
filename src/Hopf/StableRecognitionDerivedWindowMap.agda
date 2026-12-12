{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionDerivedWindowMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionDerivedWindow
import Hopf.StableRecognitionExactCoupleImageMap as ImageMap

record DiagramMap {ℓ : Level} {R : Ring ℓ} (C T : ExactDiagram R) : Type ℓ where
  private
    module C = ExactDiagram C
    module T = ExactDiagram T
  field
    U-map : LeftModuleHom C.U T.U
    V-map : LeftModuleHom C.V T.V
    W-map : LeftModuleHom C.W T.W
    DL-map : LeftModuleHom C.DL T.DL
    D-map : LeftModuleHom C.D T.D
    DN-map : LeftModuleHom C.DN T.DN
    DF-map : LeftModuleHom C.DF T.DF
    iL-square : ∀ x → fst DL-map (fst C.iL x) ≡ fst T.iL (fst D-map x)
    iN-square : ∀ x → fst DN-map (fst C.iN x) ≡ fst T.iN (fst DF-map x)
    j-square : ∀ x → fst V-map (fst C.j x) ≡ fst T.j (fst D-map x)
    kL-square : ∀ x → fst D-map (fst C.kL x) ≡ fst T.kL (fst U-map x)
    k-square : ∀ x → fst DN-map (fst C.k x) ≡ fst T.k (fst V-map x)
    jN-square : ∀ x → fst W-map (fst C.jN x) ≡ fst T.jN (fst DN-map x)

module OnMap {ℓ : Level} {R : Ring ℓ} {C T : ExactDiagram R} (f : DiagramMap C T) where
  private
    module C = ExactDiagram C
    module T = ExactDiagram T
  module C' = Derived C
  module T' = Derived T
  module SourceImage = ImageMap.OnSquare C.iL T.iL
    (DiagramMap.D-map f) (DiagramMap.DL-map f) (DiagramMap.iL-square f)
  module TargetImage = ImageMap.OnSquare C.iN T.iN
    (DiagramMap.DF-map f) (DiagramMap.DN-map f) (DiagramMap.iN-square f)

  window-map : WindowMap C'.window T'.window
  window-map .WindowMap.upper-map = DiagramMap.U-map f
  window-map .WindowMap.center-map = DiagramMap.V-map f
  window-map .WindowMap.lower-map = DiagramMap.W-map f
  window-map .WindowMap.upper-square x = DiagramMap.j-square f (fst C.kL x)
    ∙ cong (fst T.j) (DiagramMap.kL-square f x)
  window-map .WindowMap.lower-square x = DiagramMap.jN-square f (fst C.k x)
    ∙ cong (fst T.jN) (DiagramMap.k-square f x)

  module H = InducedWindow window-map

  E'-map : LeftModuleHom C'.E' T'.E'
  E'-map = H.homology-map

  j-square : ∀ x → fst E'-map (fst C'.j' x)
    ≡ fst T'.j' (fst SourceImage.map x)
  j-square = C'.I.elimProp (λ _ → LeftModuleStr.is-set (snd T'.E') _ _)
    (λ x → cong T'.H.cycle-class (T'.H.Cycles.cycle-path (DiagramMap.j-square f x))
      ∙ sym (cong (fst T'.j') (SourceImage.on-image x)))

  k-square : ∀ x → fst TargetImage.map (fst C'.k' x)
    ≡ fst T'.k' (fst E'-map x)
  k-square = SQ.elimProp (λ _ → T'.IN.is-set _ _)
    (λ x → T'.IN.path (DiagramMap.k-square f (fst x)))

  on-cycle : ∀ x → fst E'-map (C'.H.cycle-class x)
    ≡ T'.H.cycle-class (fst H.cycle-map x)
  on-cycle x = refl
