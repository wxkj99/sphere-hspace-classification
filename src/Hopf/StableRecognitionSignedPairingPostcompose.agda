{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSignedPairingPostcompose where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (not)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)

-- Postcomposition with a genuine chain-window map transports all
-- three signed identities and their actual quotient product.  No
-- multiplicativity property of the postcomposing map is required.
module At {ℓ : Level} {R : Ring ℓ} {W V T T' : Window {R = R}}
  (p : SignedPairing W V T) (h : WindowMap T T') where
  private
    module W = Window W
    module V = Window V
    module T = Window T
    module T' = Window T'
    module C = LeftModuleStr (snd T'.center)
    module L = LeftModuleStr (snd T'.lower)
    module p = SignedPairing p
    module h = WindowMap h

  pairing : SignedPairing W V T'
  pairing .SignedPairing.odd = p.odd
  pairing .SignedPairing.center-center = postcompose p.center-center h.center-map
  pairing .SignedPairing.upper-center = postcompose p.upper-center h.upper-map
  pairing .SignedPairing.center-upper = postcompose p.center-upper h.upper-map
  pairing .SignedPairing.lower-center = postcompose p.lower-center h.lower-map
  pairing .SignedPairing.center-lower = postcompose p.center-lower h.lower-map
  pairing .SignedPairing.upper-lower = postcompose p.upper-lower h.center-map
  pairing .SignedPairing.lower-upper = postcompose p.lower-upper h.center-map
  pairing .SignedPairing.leibniz x y =
    sym (h.lower-square (Bilinear.value p.center-center x y))
    ∙ cong (fst h.lower-map) (p.leibniz x y)
    ∙ IsLeftModuleHom.pres+ (snd h.lower-map)
      (Bilinear.value p.lower-center (fst W.down x) y)
      (fst (sign p.odd T.lower) (Bilinear.value p.center-lower x (fst V.down y)))
    ∙ cong (L._+_ (fst h.lower-map (Bilinear.value p.lower-center (fst W.down x) y)))
      (sign-natural p.odd h.lower-map (Bilinear.value p.center-lower x (fst V.down y)))
  pairing .SignedPairing.boundary-left x y =
    sym (h.upper-square (Bilinear.value p.upper-center x y))
    ∙ cong (fst h.center-map) (p.boundary-left x y)
    ∙ IsLeftModuleHom.pres+ (snd h.center-map)
      (Bilinear.value p.center-center (fst W.up x) y)
      (fst (sign (not p.odd) T.center) (Bilinear.value p.upper-lower x (fst V.down y)))
    ∙ cong (C._+_ (fst h.center-map (Bilinear.value p.center-center (fst W.up x) y)))
      (sign-natural (not p.odd) h.center-map (Bilinear.value p.upper-lower x (fst V.down y)))
  pairing .SignedPairing.boundary-right x y =
    sym (h.upper-square (Bilinear.value p.center-upper x y))
    ∙ cong (fst h.center-map) (p.boundary-right x y)
    ∙ IsLeftModuleHom.pres+ (snd h.center-map)
      (Bilinear.value p.lower-upper (fst W.down x) y)
      (fst (sign p.odd T.center) (Bilinear.value p.center-center x (fst V.up y)))
    ∙ cong (C._+_ (fst h.center-map (Bilinear.value p.lower-upper (fst W.down x) y)))
      (sign-natural p.odd h.center-map (Bilinear.value p.center-center x (fst V.up y)))

  private
    module Before = FromSigned p
    module After = FromSigned pairing
    module H = InducedWindow h

  cycle-square : ∀ x y
    → fst H.cycle-map (Bilinear.value Before.cycle-product x y)
      ≡ Bilinear.value After.cycle-product x y
  cycle-square x y = H.HV.Cycles.cycle-path refl

  homology-square : ∀ x y
    → fst H.homology-map (Bilinear.value Before.homology-product x y)
      ≡ Bilinear.value After.homology-product x y
  homology-square = SQ.elimProp2 (λ _ _ → SQ.squash/ _ _)
    (λ x y → cong H.HV.cycle-class (cycle-square x y))
