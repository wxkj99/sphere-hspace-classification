{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSignedWindowTransfer where

-- A surjective actual WindowMap transfers signed raw relative products.
-- Kernel compatibility is explicit for each of the seven products.
-- The three differential identities are proved on representatives and
-- extended by mere surjectivity, with all signs retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (not)
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
import Hopf.StableRecognitionSurjectiveDescent as Cover
import Hopf.StableRecognitionSurjectiveBilinearDescent as Descent

record KernelRespect {ℓ : Level} {R : Ring ℓ}
  {A B C A' B' C' : LeftModule R ℓ}
  (f : LeftModuleHom A A') (g : LeftModuleHom B B') (h : LeftModuleHom C C')
  (p : Bilinear A B C) : Type ℓ where
  field
    left : ∀ x → fst f x ≡ LeftModuleStr.0m (snd A')
      → ∀ y → fst h (Bilinear.value p x y) ≡ LeftModuleStr.0m (snd C')
    right : ∀ y → fst g y ≡ LeftModuleStr.0m (snd B')
      → ∀ x → fst h (Bilinear.value p x y) ≡ LeftModuleStr.0m (snd C')

record Surjective {ℓ : Level} {R : Ring ℓ} {W V : Window {R = R}} (f : WindowMap W V) : Type ℓ where
  field
    upper : isSurjection (fst (WindowMap.upper-map f))
    center : isSurjection (fst (WindowMap.center-map f))
    lower : isSurjection (fst (WindowMap.lower-map f))

record Compatible {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (g : WindowMap V V') (h : WindowMap T T')
  (p : SignedPairing W V T) : Type ℓ where
  private
    module f = WindowMap f
    module g = WindowMap g
    module h = WindowMap h
    module p = SignedPairing p
  field
    cc : KernelRespect f.center-map g.center-map h.center-map p.center-center
    uc : KernelRespect f.upper-map g.center-map h.upper-map p.upper-center
    cu : KernelRespect f.center-map g.upper-map h.upper-map p.center-upper
    lc : KernelRespect f.lower-map g.center-map h.lower-map p.lower-center
    cl : KernelRespect f.center-map g.lower-map h.lower-map p.center-lower
    ul : KernelRespect f.upper-map g.lower-map h.center-map p.upper-lower
    lu : KernelRespect f.lower-map g.upper-map h.center-map p.lower-upper

module Transfer {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (f-onto : Surjective f)
  (g : WindowMap V V') (g-onto : Surjective g)
  (h : WindowMap T T') (p : SignedPairing W V T) (compatible : Compatible f g h p) where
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
    module p = SignedPairing p
    module C = LeftModuleStr (snd T'.center)
    module L = LeftModuleStr (snd T'.lower)
    module HC = IsLeftModuleHom (snd h.center-map)
    module HL = IsLeftModuleHom (snd h.lower-map)
    module FU = Cover.Cover f.upper-map (Surjective.upper f-onto)
    module FC = Cover.Cover f.center-map (Surjective.center f-onto)
    module GU = Cover.Cover g.upper-map (Surjective.upper g-onto)
    module GC = Cover.Cover g.center-map (Surjective.center g-onto)

  module Descended {A B C A' B' C' : LeftModule R ℓ}
    (u : LeftModuleHom A A') (us : isSurjection (fst u))
    (v : LeftModuleHom B B') (vs : isSurjection (fst v))
    (w : LeftModuleHom C C') (m : Bilinear A B C) (kernels : KernelRespect u v w m) =
    Descent.Both u us v vs (Descent.postcompose m w)
      (KernelRespect.left kernels) (KernelRespect.right kernels)

  module CC = Descended f.center-map (Surjective.center f-onto) g.center-map (Surjective.center g-onto)
    h.center-map p.center-center (Compatible.cc compatible)
  module UC = Descended f.upper-map (Surjective.upper f-onto) g.center-map (Surjective.center g-onto)
    h.upper-map p.upper-center (Compatible.uc compatible)
  module CU = Descended f.center-map (Surjective.center f-onto) g.upper-map (Surjective.upper g-onto)
    h.upper-map p.center-upper (Compatible.cu compatible)
  module LC = Descended f.lower-map (Surjective.lower f-onto) g.center-map (Surjective.center g-onto)
    h.lower-map p.lower-center (Compatible.lc compatible)
  module CL = Descended f.center-map (Surjective.center f-onto) g.lower-map (Surjective.lower g-onto)
    h.lower-map p.center-lower (Compatible.cl compatible)
  module UL = Descended f.upper-map (Surjective.upper f-onto) g.lower-map (Surjective.lower g-onto)
    h.center-map p.upper-lower (Compatible.ul compatible)
  module LU = Descended f.lower-map (Surjective.lower f-onto) g.upper-map (Surjective.upper g-onto)
    h.center-map p.lower-upper (Compatible.lu compatible)

  leibniz : ∀ x y → fst T'.down (Bilinear.value CC.product x y)
    ≡ L._+_ (Bilinear.value LC.product (fst W'.down x) y)
      (fst (sign p.odd T'.lower) (Bilinear.value CL.product x (fst V'.down y)))
  leibniz = FC.elimProp (λ _ → isPropΠ (λ _ → L.is-set _ _))
    (λ x → GC.elimProp (λ _ → L.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.down (Bilinear.value CC.product (fst f.center-map x) (fst g.center-map y))
      ≡ L._+_ (Bilinear.value LC.product (fst W'.down (fst f.center-map x)) (fst g.center-map y))
        (fst (sign p.odd T'.lower)
          (Bilinear.value CL.product (fst f.center-map x) (fst V'.down (fst g.center-map y))))
    on x y = cong (fst T'.down) (CC.on-representatives x y)
      ∙ sym (h.lower-square (Bilinear.value p.center-center x y))
      ∙ cong (fst h.lower-map) (p.leibniz x y)
      ∙ HL.pres+ _ _
      ∙ cong₂ L._+_
        (sym (LC.on-representatives (fst W.down x) y)
          ∙ cong (λ z → Bilinear.value LC.product z (fst g.center-map y)) (f.lower-square x))
        (sign-natural p.odd h.lower-map (Bilinear.value p.center-lower x (fst V.down y))
          ∙ cong (fst (sign p.odd T'.lower))
            (sym (CL.on-representatives x (fst V.down y))
              ∙ cong (Bilinear.value CL.product (fst f.center-map x)) (g.lower-square y)))

  boundary-left : ∀ x y → fst T'.up (Bilinear.value UC.product x y)
    ≡ C._+_ (Bilinear.value CC.product (fst W'.up x) y)
      (fst (sign (not p.odd) T'.center) (Bilinear.value UL.product x (fst V'.down y)))
  boundary-left = FU.elimProp (λ _ → isPropΠ (λ _ → C.is-set _ _))
    (λ x → GC.elimProp (λ _ → C.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.up (Bilinear.value UC.product (fst f.upper-map x) (fst g.center-map y))
      ≡ C._+_ (Bilinear.value CC.product (fst W'.up (fst f.upper-map x)) (fst g.center-map y))
        (fst (sign (not p.odd) T'.center)
          (Bilinear.value UL.product (fst f.upper-map x) (fst V'.down (fst g.center-map y))))
    on x y = cong (fst T'.up) (UC.on-representatives x y)
      ∙ sym (h.upper-square (Bilinear.value p.upper-center x y))
      ∙ cong (fst h.center-map) (p.boundary-left x y)
      ∙ HC.pres+ _ _
      ∙ cong₂ C._+_
        (sym (CC.on-representatives (fst W.up x) y)
          ∙ cong (λ z → Bilinear.value CC.product z (fst g.center-map y)) (f.upper-square x))
        (sign-natural (not p.odd) h.center-map (Bilinear.value p.upper-lower x (fst V.down y))
          ∙ cong (fst (sign (not p.odd) T'.center))
            (sym (UL.on-representatives x (fst V.down y))
              ∙ cong (Bilinear.value UL.product (fst f.upper-map x)) (g.lower-square y)))

  boundary-right : ∀ x y → fst T'.up (Bilinear.value CU.product x y)
    ≡ C._+_ (Bilinear.value LU.product (fst W'.down x) y)
      (fst (sign p.odd T'.center) (Bilinear.value CC.product x (fst V'.up y)))
  boundary-right = FC.elimProp (λ _ → isPropΠ (λ _ → C.is-set _ _))
    (λ x → GU.elimProp (λ _ → C.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.up (Bilinear.value CU.product (fst f.center-map x) (fst g.upper-map y))
      ≡ C._+_ (Bilinear.value LU.product (fst W'.down (fst f.center-map x)) (fst g.upper-map y))
        (fst (sign p.odd T'.center)
          (Bilinear.value CC.product (fst f.center-map x) (fst V'.up (fst g.upper-map y))))
    on x y = cong (fst T'.up) (CU.on-representatives x y)
      ∙ sym (h.upper-square (Bilinear.value p.center-upper x y))
      ∙ cong (fst h.center-map) (p.boundary-right x y)
      ∙ HC.pres+ _ _
      ∙ cong₂ C._+_
        (sym (LU.on-representatives (fst W.down x) y)
          ∙ cong (λ z → Bilinear.value LU.product z (fst g.upper-map y)) (f.lower-square x))
        (sign-natural p.odd h.center-map (Bilinear.value p.center-center x (fst V.up y))
          ∙ cong (fst (sign p.odd T'.center))
            (sym (CC.on-representatives x (fst V.up y))
              ∙ cong (Bilinear.value CC.product (fst f.center-map x)) (g.upper-square y)))

  pairing : SignedPairing W' V' T'
  pairing .SignedPairing.odd = p.odd
  pairing .SignedPairing.center-center = CC.product
  pairing .SignedPairing.upper-center = UC.product
  pairing .SignedPairing.center-upper = CU.product
  pairing .SignedPairing.lower-center = LC.product
  pairing .SignedPairing.center-lower = CL.product
  pairing .SignedPairing.upper-lower = UL.product
  pairing .SignedPairing.lower-upper = LU.product
  pairing .SignedPairing.leibniz = leibniz
  pairing .SignedPairing.boundary-left = boundary-left
  pairing .SignedPairing.boundary-right = boundary-right

  module OnHomology = FromSigned pairing
