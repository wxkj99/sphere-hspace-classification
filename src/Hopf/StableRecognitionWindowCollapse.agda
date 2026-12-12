{-# OPTIONS --safe #-}
module Hopf.StableRecognitionWindowCollapse where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates

module At {ℓ : Level} {R : Ring ℓ} (W : Window {R = R})
  (upper-small : isContr (fst (Window.upper W)))
  (lower-small : isContr (fst (Window.lower W))) where
  open Window W
  private
    module C = LeftModuleStr (snd center)
    module U = LeftModuleStr (snd upper)
    module L = LeftModuleStr (snd lower)
  module H = Homology W

  up-zero : ∀ x → fst up x ≡ C.0m
  up-zero x = cong (fst up) (isContr→isProp upper-small x U.0m)
    ∙ IsLeftModuleHom.pres0 (snd up)

  down-zero : ∀ x → fst down x ≡ L.0m
  down-zero x = isContr→isProp lower-small _ _

  to-cycle : LeftModuleHom center H.Cycles.H₁-module
  fst to-cycle x = x , down-zero x
  snd to-cycle .IsLeftModuleHom.pres0 = H.Cycles.cycle-path refl
  snd to-cycle .IsLeftModuleHom.pres+ x y = H.Cycles.cycle-path refl
  snd to-cycle .IsLeftModuleHom.pres- x = H.Cycles.cycle-path refl
  snd to-cycle .IsLeftModuleHom.pres⋆ r x = H.Cycles.cycle-path refl

  related : (x y : H.Cycles.H₁) → H.Quotient.BoundaryRelated x y → fst x ≡ fst y
  related x y (a , p) = sym (C.+IdL (fst x))
    ∙ cong (λ z → C._+_ z (fst x)) (sym (up-zero a)) ∙ cong fst p

  projection : LeftModuleHom H.H-module center
  fst projection = SQ.rec C.is-set fst related
  snd projection .IsLeftModuleHom.pres0 = refl
  snd projection .IsLeftModuleHom.pres+ = SQ.elimProp2 (λ _ _ → C.is-set _ _) (λ _ _ → refl)
  snd projection .IsLeftModuleHom.pres- = SQ.elimProp (λ _ → C.is-set _ _) (λ _ → refl)
  snd projection .IsLeftModuleHom.pres⋆ r = SQ.elimProp (λ _ → C.is-set _ _) (λ _ → refl)

  insertion : LeftModuleHom center H.H-module
  insertion = compLeftModuleHom to-cycle H.Quotient.class-map

  coordinates : LinearIso H.H-module center
  coordinates .LinearIso.forward = projection
  coordinates .LinearIso.backward = insertion
  coordinates .LinearIso.section x = refl
  coordinates .LinearIso.retract = SQ.elimProp (λ _ → SQ.squash/ _ _)
    (λ x → cong H.cycle-class (H.Cycles.cycle-path refl))
