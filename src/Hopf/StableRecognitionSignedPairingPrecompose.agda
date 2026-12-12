{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSignedPairingPrecompose where

-- Precompose both inputs by genuine window maps.  All seven products,
-- all three signed formulas, and the actual homology product are kept.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing

precompose : ∀ {ℓ} {R : Ring ℓ} {A B C A' B' : LeftModule R ℓ}
  → Bilinear A B C → LeftModuleHom A' A → LeftModuleHom B' B → Bilinear A' B' C
precompose p f g .Bilinear.value x y = Bilinear.value p (fst f x) (fst g y)
precompose p f g .Bilinear.left y = snd (compLeftModuleHom f (Bilinear.left-map p (fst g y)))
precompose p f g .Bilinear.right x = snd (compLeftModuleHom g (Bilinear.right-map p (fst f x)))

module At {ℓ : Level} {R : Ring ℓ} {W V T W' V' : Window {R = R}}
  (p : SignedPairing W V T) (f : WindowMap W' W) (g : WindowMap V' V) where
  private
    module p = SignedPairing p
    module f = WindowMap f
    module g = WindowMap g
    module T = Window T
    module C = LeftModuleStr (snd T.center)
    module L = LeftModuleStr (snd T.lower)

  pairing : SignedPairing W' V' T
  pairing .SignedPairing.odd = p.odd
  pairing .SignedPairing.center-center = precompose p.center-center f.center-map g.center-map
  pairing .SignedPairing.upper-center = precompose p.upper-center f.upper-map g.center-map
  pairing .SignedPairing.center-upper = precompose p.center-upper f.center-map g.upper-map
  pairing .SignedPairing.lower-center = precompose p.lower-center f.lower-map g.center-map
  pairing .SignedPairing.center-lower = precompose p.center-lower f.center-map g.lower-map
  pairing .SignedPairing.upper-lower = precompose p.upper-lower f.upper-map g.lower-map
  pairing .SignedPairing.lower-upper = precompose p.lower-upper f.lower-map g.upper-map
  pairing .SignedPairing.leibniz x y = p.leibniz (fst f.center-map x) (fst g.center-map y)
    ∙ cong₂ L._+_
      (cong (λ z → Bilinear.value p.lower-center z (fst g.center-map y)) (sym (f.lower-square x)))
      (cong (λ z → fst (sign p.odd T.lower) (Bilinear.value p.center-lower (fst f.center-map x) z))
        (sym (g.lower-square y)))
  pairing .SignedPairing.boundary-left x y = p.boundary-left (fst f.upper-map x) (fst g.center-map y)
    ∙ cong₂ C._+_
      (cong (λ z → Bilinear.value p.center-center z (fst g.center-map y)) (sym (f.upper-square x)))
      (cong (λ z → fst (sign _ T.center) (Bilinear.value p.upper-lower (fst f.upper-map x) z))
        (sym (g.lower-square y)))
  pairing .SignedPairing.boundary-right x y = p.boundary-right (fst f.center-map x) (fst g.upper-map y)
    ∙ cong₂ C._+_
      (cong (λ z → Bilinear.value p.lower-upper z (fst g.upper-map y)) (sym (f.lower-square x)))
      (cong (λ z → fst (sign p.odd T.center) (Bilinear.value p.center-center (fst f.center-map x) z))
        (sym (g.upper-square y)))

  private
    module Before = FromSigned p
    module After = FromSigned pairing
    module F = InducedWindow f
    module G = InducedWindow g

  cycle-square : ∀ x y
    → Bilinear.value Before.cycle-product (fst F.cycle-map x) (fst G.cycle-map y)
      ≡ Bilinear.value After.cycle-product x y
  cycle-square x y = Before.HT.Cycles.cycle-path refl

  homology-square : ∀ x y
    → Bilinear.value Before.homology-product (fst F.homology-map x) (fst G.homology-map y)
      ≡ Bilinear.value After.homology-product x y
  homology-square = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _)
    (λ x y → cong Before.HT.cycle-class (cycle-square x y))
