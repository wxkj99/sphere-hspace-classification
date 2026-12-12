{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionHomologyPairing where

-- Actual bilinear products on cycles descend to the existing native
-- kernel/image quotients, with explicit boundary witnesses. This is an
-- algebraic construction to be fed by the actual geometric formulas;
-- it is not an assumed multiplicative spectral sequence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear

record CyclePairing {ℓ : Level} {R : Ring ℓ} (W V T : Window {R = R}) : Type ℓ where
  private
    module W = Homology W
    module V = Homology V
    module T = Homology T
  field
    cycles : Bilinear W.Cycles.H₁-module V.Cycles.H₁-module T.Cycles.H₁-module
    left-boundary : fst (Window.upper W) → V.Cycles.H₁ → fst (Window.upper T)
    right-boundary : W.Cycles.H₁ → fst (Window.upper V) → fst (Window.upper T)
    left-boundary-law : ∀ a y → fst T.boundary-to-cycles (left-boundary a y)
      ≡ Bilinear.value cycles (fst W.boundary-to-cycles a) y
    right-boundary-law : ∀ x b → fst T.boundary-to-cycles (right-boundary x b)
      ≡ Bilinear.value cycles x (fst V.boundary-to-cycles b)

module Induced {ℓ : Level} {R : Ring ℓ} {W V T : Window {R = R}}
  (p : CyclePairing W V T) where
  module W = Homology W
  module V = Homology V
  module T = Homology T
  private
    module TC = LeftModuleStr (snd T.Cycles.H₁-module)
    module WH = LeftModuleStr (snd W.H-module)
    module VH = LeftModuleStr (snd V.H-module)
    module TH = LeftModuleStr (snd T.H-module)
    module p = CyclePairing p
    module b = Bilinear p.cycles

  on-cycles : W.Cycles.H₁ → V.Cycles.H₁ → T.H
  on-cycles x y = T.cycle-class (b.value x y)

  respects-left : (x x' : W.Cycles.H₁) (y : V.Cycles.H₁)
    → W.Quotient.BoundaryRelated x x' → on-cycles x y ≡ on-cycles x' y
  respects-left x x' y (a , relation) = SQ.eq/ (b.value x y) (b.value x' y)
    (p.left-boundary a y ,
      cong (λ z → TC._+_ z (b.value x y)) (p.left-boundary-law a y)
      ∙ sym (IsLeftModuleHom.pres+ (b.left y) (fst W.boundary-to-cycles a) x)
      ∙ cong (λ z → b.value z y) relation)

  respects-right : (x : W.Cycles.H₁) (y y' : V.Cycles.H₁)
    → V.Quotient.BoundaryRelated y y' → on-cycles x y ≡ on-cycles x y'
  respects-right x y y' (a , relation) = SQ.eq/ (b.value x y) (b.value x y')
    (p.right-boundary x a ,
      cong (λ z → TC._+_ z (b.value x y)) (p.right-boundary-law x a)
      ∙ sym (IsLeftModuleHom.pres+ (b.right x) (fst V.boundary-to-cycles a) y)
      ∙ cong (b.value x) relation)

  product : W.H → V.H → T.H
  product = SQ.rec2 TH.is-set on-cycles respects-left respects-right

  product-on-cycles : ∀ x y → product (W.cycle-class x) (V.cycle-class y)
    ≡ T.cycle-class (b.value x y)
  product-on-cycles x y = refl

  bilinear : Bilinear W.H-module V.H-module T.H-module
  bilinear .Bilinear.value = product
  bilinear .Bilinear.left y .IsLeftModuleHom.pres0 =
    SQ.elimProp {P = λ z → product WH.0m z ≡ TH.0m}
      (λ _ → TH.is-set _ _) (λ z → cong T.cycle-class (IsLeftModuleHom.pres0 (b.left z))) y
  bilinear .Bilinear.left y .IsLeftModuleHom.pres+ x x' =
    SQ.elimProp3 {P = λ u v z → product (WH._+_ u v) z ≡ TH._+_ (product u z) (product v z)}
      (λ _ _ _ → TH.is-set _ _)
      (λ u v z → cong T.cycle-class (IsLeftModuleHom.pres+ (b.left z) u v)) x x' y
  bilinear .Bilinear.left y .IsLeftModuleHom.pres- x =
    SQ.elimProp2 {P = λ u z → product (WH.- u) z ≡ TH.- (product u z)}
      (λ _ _ → TH.is-set _ _)
      (λ u z → cong T.cycle-class (IsLeftModuleHom.pres- (b.left z) u)) x y
  bilinear .Bilinear.left y .IsLeftModuleHom.pres⋆ r x =
    SQ.elimProp2 {P = λ u z → product (WH._⋆_ r u) z ≡ TH._⋆_ r (product u z)}
      (λ _ _ → TH.is-set _ _)
      (λ u z → cong T.cycle-class (IsLeftModuleHom.pres⋆ (b.left z) r u)) x y
  bilinear .Bilinear.right x .IsLeftModuleHom.pres0 =
    SQ.elimProp {P = λ u → product u VH.0m ≡ TH.0m}
      (λ _ → TH.is-set _ _) (λ u → cong T.cycle-class (IsLeftModuleHom.pres0 (b.right u))) x
  bilinear .Bilinear.right x .IsLeftModuleHom.pres+ y y' =
    SQ.elimProp3 {P = λ u v z → product u (VH._+_ v z) ≡ TH._+_ (product u v) (product u z)}
      (λ _ _ _ → TH.is-set _ _)
      (λ u v z → cong T.cycle-class (IsLeftModuleHom.pres+ (b.right u) v z)) x y y'
  bilinear .Bilinear.right x .IsLeftModuleHom.pres- y =
    SQ.elimProp2 {P = λ u z → product u (VH.- z) ≡ TH.- (product u z)}
      (λ _ _ → TH.is-set _ _)
      (λ u z → cong T.cycle-class (IsLeftModuleHom.pres- (b.right u) z)) x y
  bilinear .Bilinear.right x .IsLeftModuleHom.pres⋆ r y =
    SQ.elimProp2 {P = λ u z → product u (VH._⋆_ r z) ≡ TH._⋆_ r (product u z)}
      (λ _ _ → TH.is-set _ _)
      (λ u z → cong T.cycle-class (IsLeftModuleHom.pres⋆ (b.right u) r z)) x y

module Natural {ℓ : Level} {R : Ring ℓ}
  {W V T W' V' T' : Window {R = R}}
  (p : CyclePairing W V T) (p' : CyclePairing W' V' T')
  (f : WindowMap W W') (g : WindowMap V V') (h : WindowMap T T')
  (square : ∀ x y → fst (InducedWindow.cycle-map h) (Bilinear.value (CyclePairing.cycles p) x y)
    ≡ Bilinear.value (CyclePairing.cycles p')
      (fst (InducedWindow.cycle-map f) x) (fst (InducedWindow.cycle-map g) y)) where
  module P = Induced p
  module P' = Induced p'
  module F = InducedWindow f
  module G = InducedWindow g
  module H = InducedWindow h

  homology-square : ∀ x y → fst H.homology-map (P.product x y)
    ≡ P'.product (fst F.homology-map x) (fst G.homology-map y)
  homology-square = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _)
    (λ x y → cong H.HV.cycle-class (square x y))
