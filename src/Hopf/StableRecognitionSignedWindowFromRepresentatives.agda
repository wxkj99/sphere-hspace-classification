{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSignedWindowFromRepresentatives where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; not)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionSignedWindowTransfer using (Surjective)
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo; sign-trivial)
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as Raw
import Hopf.StableRecognitionWindowProductRepresentatives as Representatives
import Hopf.StableRecognitionSurjectiveDescent as Cover

-- The current page products already exist by induction.  Transfer the
-- actual raw equations directly to THOSE products, using their actual
-- representative formulas.  Thus no second descent product is silently
-- substituted, and current kernels are a consequence, not a premise.
module At {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (fs : Surjective f)
  (g : WindowMap V V') (gs : Surjective g) (h : WindowMap T T')
  (raw : Raw.Products W V T) (laws : Raw.RawLaws raw)
  (page : Raw.Products W' V' T')
  (rep : Representatives.Representatives f g h raw page)
  (center-two : ExponentTwo (Window.center T'))
  (lower-two : ExponentTwo (Window.lower T')) (odd : Bool) where
  private
    module W = Window W
    module V = Window V
    module T = Window T
    module W' = Window W'
    module V' = Window V'
    module T' = Window T'
    module f = WindowMap f
    module g = WindowMap g
    module h = WindowMap h
    module raw = Raw.Products raw
    module page = Raw.Products page
    module rep = Representatives.Representatives rep
    module laws = Raw.RawLaws laws
    module C = LeftModuleStr (snd T'.center)
    module L = LeftModuleStr (snd T'.lower)
    module Center = Raw.ProjectEquation h.center-map center-two
    module Lower = Raw.ProjectEquation h.lower-map lower-two
    module FU = Cover.Cover f.upper-map (Surjective.upper fs)
    module FC = Cover.Cover f.center-map (Surjective.center fs)
    module GU = Cover.Cover g.upper-map (Surjective.upper gs)
    module GC = Cover.Cover g.center-map (Surjective.center gs)

  leibniz : ∀ x y → fst T'.down (Bilinear.value page.cc x y)
    ≡ L._+_ (Bilinear.value page.lc (fst W'.down x) y)
      (Bilinear.value page.cl x (fst V'.down y))
  leibniz = FC.elimProp (λ _ → isPropΠ (λ _ → L.is-set _ _))
    (λ x → GC.elimProp (λ _ → L.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.down (Bilinear.value page.cc (fst f.center-map x) (fst g.center-map y))
      ≡ L._+_
        (Bilinear.value page.lc (fst W'.down (fst f.center-map x)) (fst g.center-map y))
        (Bilinear.value page.cl (fst f.center-map x) (fst V'.down (fst g.center-map y)))
    on x y = cong (fst T'.down) (sym (rep.cc x y))
      ∙ sym (h.lower-square (Bilinear.value raw.cc x y))
      ∙ Lower.project laws.leibniz-signs _ _ _ (laws.leibniz x y)
      ∙ cong₂ L._+_
        (rep.lc (fst W.down x) y
         ∙ cong (λ z → Bilinear.value page.lc z (fst g.center-map y)) (f.lower-square x))
        (rep.cl x (fst V.down y)
         ∙ cong (Bilinear.value page.cl (fst f.center-map x)) (g.lower-square y))

  boundary-left : ∀ x y → fst T'.up (Bilinear.value page.uc x y)
    ≡ C._+_ (Bilinear.value page.cc (fst W'.up x) y)
      (Bilinear.value page.ul x (fst V'.down y))
  boundary-left = FU.elimProp (λ _ → isPropΠ (λ _ → C.is-set _ _))
    (λ x → GC.elimProp (λ _ → C.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.up (Bilinear.value page.uc (fst f.upper-map x) (fst g.center-map y))
      ≡ C._+_
        (Bilinear.value page.cc (fst W'.up (fst f.upper-map x)) (fst g.center-map y))
        (Bilinear.value page.ul (fst f.upper-map x) (fst V'.down (fst g.center-map y)))
    on x y = cong (fst T'.up) (sym (rep.uc x y))
      ∙ sym (h.upper-square (Bilinear.value raw.uc x y))
      ∙ Center.project laws.left-signs _ _ _ (laws.boundary-left x y)
      ∙ cong₂ C._+_
        (rep.cc (fst W.up x) y
         ∙ cong (λ z → Bilinear.value page.cc z (fst g.center-map y)) (f.upper-square x))
        (rep.ul x (fst V.down y)
         ∙ cong (Bilinear.value page.ul (fst f.upper-map x)) (g.lower-square y))

  boundary-right : ∀ x y → fst T'.up (Bilinear.value page.cu x y)
    ≡ C._+_ (Bilinear.value page.lu (fst W'.down x) y)
      (Bilinear.value page.cc x (fst V'.up y))
  boundary-right = FC.elimProp (λ _ → isPropΠ (λ _ → C.is-set _ _))
    (λ x → GU.elimProp (λ _ → C.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.up (Bilinear.value page.cu (fst f.center-map x) (fst g.upper-map y))
      ≡ C._+_
        (Bilinear.value page.lu (fst W'.down (fst f.center-map x)) (fst g.upper-map y))
        (Bilinear.value page.cc (fst f.center-map x) (fst V'.up (fst g.upper-map y)))
    on x y = cong (fst T'.up) (sym (rep.cu x y))
      ∙ sym (h.upper-square (Bilinear.value raw.cu x y))
      ∙ Center.project laws.right-signs _ _ _ (laws.boundary-right x y)
      ∙ cong₂ C._+_
        (rep.lu (fst W.down x) y
         ∙ cong (λ z → Bilinear.value page.lu z (fst g.upper-map y)) (f.lower-square x))
        (rep.cc x (fst V.up y)
         ∙ cong (Bilinear.value page.cc (fst f.center-map x)) (g.upper-square y))

  pairing : SignedPairing W' V' T'
  pairing .SignedPairing.odd = odd
  pairing .SignedPairing.center-center = page.cc
  pairing .SignedPairing.upper-center = page.uc
  pairing .SignedPairing.center-upper = page.cu
  pairing .SignedPairing.lower-center = page.lc
  pairing .SignedPairing.center-lower = page.cl
  pairing .SignedPairing.upper-lower = page.ul
  pairing .SignedPairing.lower-upper = page.lu
  pairing .SignedPairing.leibniz x y = leibniz x y
    ∙ cong (L._+_ (Bilinear.value page.lc (fst W'.down x) y))
      (sym (sign-trivial T'.lower lower-two odd (Bilinear.value page.cl x (fst V'.down y))))
  pairing .SignedPairing.boundary-left x y = boundary-left x y
    ∙ cong (C._+_ (Bilinear.value page.cc (fst W'.up x) y))
      (sym (sign-trivial T'.center center-two (not odd) (Bilinear.value page.ul x (fst V'.down y))))
  pairing .SignedPairing.boundary-right x y = boundary-right x y
    ∙ cong (C._+_ (Bilinear.value page.lu (fst W'.down x) y))
      (sym (sign-trivial T'.center center-two odd (Bilinear.value page.cc x (fst V'.up y))))

  kernels : Raw.Compatible f g h raw
  kernels = Representatives.FromRepresentatives.kernels f g h raw page rep
