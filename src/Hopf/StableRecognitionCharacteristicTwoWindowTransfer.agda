{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionCharacteristicTwoWindowTransfer where

-- Raw relative groups retain their actual signs.  The target page
-- groups have exponent two, so any explicitly signed three-term raw
-- identity projects to the required page identity.  This does not
-- assert exponent two for raw relative or D groups.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; not)
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionSignedWindowTransfer using (KernelRespect; Surjective)
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo; sign-trivial)
import Hopf.StableRecognitionSurjectiveDescent as Cover
import Hopf.StableRecognitionSurjectiveBilinearDescent as Descent

record Signs : Type where
  field
    result left right : Bool

Equation : ∀ {ℓ} {R : Ring ℓ} (A : LeftModule R ℓ) → Signs
  → fst A → fst A → fst A → Type ℓ
Equation A σ x y z = fst (sign (Signs.result σ) A) x
  ≡ LeftModuleStr._+_ (snd A) (fst (sign (Signs.left σ) A) y) (fst (sign (Signs.right σ) A) z)

module ProjectEquation {ℓ : Level} {R : Ring ℓ} {A B : LeftModule R ℓ}
  (f : LeftModuleHom A B) (two : ExponentTwo B) where
  private
    module B = LeftModuleStr (snd B)

  erase : (negative : Bool) (x : fst A)
    → fst f (fst (sign negative A) x) ≡ fst f x
  erase negative x = sign-natural negative f x ∙ sign-trivial B two negative (fst f x)

  project : (σ : Signs) (x y z : fst A) → Equation A σ x y z
    → fst f x ≡ B._+_ (fst f y) (fst f z)
  project σ x y z equation = sym (erase (Signs.result σ) x)
    ∙ cong (fst f) equation
    ∙ IsLeftModuleHom.pres+ (snd f) _ _
    ∙ cong₂ B._+_ (erase (Signs.left σ) y) (erase (Signs.right σ) z)

record Products {ℓ : Level} {R : Ring ℓ} (W V T : Window {R = R}) : Type ℓ where
  private
    module W = Window W
    module V = Window V
    module T = Window T
  field
    cc : Bilinear W.center V.center T.center
    uc : Bilinear W.upper V.center T.upper
    cu : Bilinear W.center V.upper T.upper
    lc : Bilinear W.lower V.center T.lower
    cl : Bilinear W.center V.lower T.lower
    ul : Bilinear W.upper V.lower T.center
    lu : Bilinear W.lower V.upper T.center

record RawLaws {ℓ : Level} {R : Ring ℓ} {W V T : Window {R = R}}
  (p : Products W V T) : Type ℓ where
  private
    module W = Window W
    module V = Window V
    module T = Window T
    module p = Products p
  field
    leibniz-signs left-signs right-signs : Signs
    leibniz : ∀ x y → Equation T.lower leibniz-signs
      (fst T.down (Bilinear.value p.cc x y))
      (Bilinear.value p.lc (fst W.down x) y)
      (Bilinear.value p.cl x (fst V.down y))
    boundary-left : ∀ x y → Equation T.center left-signs
      (fst T.up (Bilinear.value p.uc x y))
      (Bilinear.value p.cc (fst W.up x) y)
      (Bilinear.value p.ul x (fst V.down y))
    boundary-right : ∀ x y → Equation T.center right-signs
      (fst T.up (Bilinear.value p.cu x y))
      (Bilinear.value p.lu (fst W.down x) y)
      (Bilinear.value p.cc x (fst V.up y))

record Compatible {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (g : WindowMap V V') (h : WindowMap T T')
  (p : Products W V T) : Type ℓ where
  private
    module f = WindowMap f
    module g = WindowMap g
    module h = WindowMap h
    module p = Products p
  field
    cc : KernelRespect f.center-map g.center-map h.center-map p.cc
    uc : KernelRespect f.upper-map g.center-map h.upper-map p.uc
    cu : KernelRespect f.center-map g.upper-map h.upper-map p.cu
    lc : KernelRespect f.lower-map g.center-map h.lower-map p.lc
    cl : KernelRespect f.center-map g.lower-map h.lower-map p.cl
    ul : KernelRespect f.upper-map g.lower-map h.center-map p.ul
    lu : KernelRespect f.lower-map g.upper-map h.center-map p.lu

module Transfer {ℓ : Level} {R : Ring ℓ} {W V T W' V' T' : Window {R = R}}
  (f : WindowMap W W') (f-onto : Surjective f)
  (g : WindowMap V V') (g-onto : Surjective g)
  (h : WindowMap T T') (p : Products W V T)
  (laws : RawLaws p) (compatible : Compatible f g h p)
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
    module p = Products p
    module laws = RawLaws laws
    module C = LeftModuleStr (snd T'.center)
    module L = LeftModuleStr (snd T'.lower)
    module Center = ProjectEquation h.center-map center-two
    module Lower = ProjectEquation h.lower-map lower-two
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
    h.center-map p.cc (Compatible.cc compatible)
  module UC = Descended f.upper-map (Surjective.upper f-onto) g.center-map (Surjective.center g-onto)
    h.upper-map p.uc (Compatible.uc compatible)
  module CU = Descended f.center-map (Surjective.center f-onto) g.upper-map (Surjective.upper g-onto)
    h.upper-map p.cu (Compatible.cu compatible)
  module LC = Descended f.lower-map (Surjective.lower f-onto) g.center-map (Surjective.center g-onto)
    h.lower-map p.lc (Compatible.lc compatible)
  module CL = Descended f.center-map (Surjective.center f-onto) g.lower-map (Surjective.lower g-onto)
    h.lower-map p.cl (Compatible.cl compatible)
  module UL = Descended f.upper-map (Surjective.upper f-onto) g.lower-map (Surjective.lower g-onto)
    h.center-map p.ul (Compatible.ul compatible)
  module LU = Descended f.lower-map (Surjective.lower f-onto) g.upper-map (Surjective.upper g-onto)
    h.center-map p.lu (Compatible.lu compatible)

  leibniz : ∀ x y → fst T'.down (Bilinear.value CC.product x y)
    ≡ L._+_ (Bilinear.value LC.product (fst W'.down x) y)
      (Bilinear.value CL.product x (fst V'.down y))
  leibniz = FC.elimProp (λ _ → isPropΠ (λ _ → L.is-set _ _))
    (λ x → GC.elimProp (λ _ → L.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.down (Bilinear.value CC.product (fst f.center-map x) (fst g.center-map y))
      ≡ L._+_ (Bilinear.value LC.product (fst W'.down (fst f.center-map x)) (fst g.center-map y))
        (Bilinear.value CL.product (fst f.center-map x) (fst V'.down (fst g.center-map y)))
    on x y = cong (fst T'.down) (CC.on-representatives x y)
      ∙ sym (h.lower-square (Bilinear.value p.cc x y))
      ∙ Lower.project laws.leibniz-signs _ _ _ (laws.leibniz x y)
      ∙ cong₂ L._+_
        (sym (LC.on-representatives (fst W.down x) y)
          ∙ cong (λ z → Bilinear.value LC.product z (fst g.center-map y)) (f.lower-square x))
        (sym (CL.on-representatives x (fst V.down y))
          ∙ cong (Bilinear.value CL.product (fst f.center-map x)) (g.lower-square y))

  boundary-left : ∀ x y → fst T'.up (Bilinear.value UC.product x y)
    ≡ C._+_ (Bilinear.value CC.product (fst W'.up x) y)
      (Bilinear.value UL.product x (fst V'.down y))
  boundary-left = FU.elimProp (λ _ → isPropΠ (λ _ → C.is-set _ _))
    (λ x → GC.elimProp (λ _ → C.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.up (Bilinear.value UC.product (fst f.upper-map x) (fst g.center-map y))
      ≡ C._+_ (Bilinear.value CC.product (fst W'.up (fst f.upper-map x)) (fst g.center-map y))
        (Bilinear.value UL.product (fst f.upper-map x) (fst V'.down (fst g.center-map y)))
    on x y = cong (fst T'.up) (UC.on-representatives x y)
      ∙ sym (h.upper-square (Bilinear.value p.uc x y))
      ∙ Center.project laws.left-signs _ _ _ (laws.boundary-left x y)
      ∙ cong₂ C._+_
        (sym (CC.on-representatives (fst W.up x) y)
          ∙ cong (λ z → Bilinear.value CC.product z (fst g.center-map y)) (f.upper-square x))
        (sym (UL.on-representatives x (fst V.down y))
          ∙ cong (Bilinear.value UL.product (fst f.upper-map x)) (g.lower-square y))

  boundary-right : ∀ x y → fst T'.up (Bilinear.value CU.product x y)
    ≡ C._+_ (Bilinear.value LU.product (fst W'.down x) y)
      (Bilinear.value CC.product x (fst V'.up y))
  boundary-right = FC.elimProp (λ _ → isPropΠ (λ _ → C.is-set _ _))
    (λ x → GU.elimProp (λ _ → C.is-set _ _) (on x))
    where
    on : ∀ x y → fst T'.up (Bilinear.value CU.product (fst f.center-map x) (fst g.upper-map y))
      ≡ C._+_ (Bilinear.value LU.product (fst W'.down (fst f.center-map x)) (fst g.upper-map y))
        (Bilinear.value CC.product (fst f.center-map x) (fst V'.up (fst g.upper-map y)))
    on x y = cong (fst T'.up) (CU.on-representatives x y)
      ∙ sym (h.upper-square (Bilinear.value p.cu x y))
      ∙ Center.project laws.right-signs _ _ _ (laws.boundary-right x y)
      ∙ cong₂ C._+_
        (sym (LU.on-representatives (fst W.down x) y)
          ∙ cong (λ z → Bilinear.value LU.product z (fst g.upper-map y)) (f.lower-square x))
        (sym (CC.on-representatives x (fst V.up y))
          ∙ cong (Bilinear.value CC.product (fst f.center-map x)) (g.upper-square y))

  pairing : SignedPairing W' V' T'
  pairing .SignedPairing.odd = odd
  pairing .SignedPairing.center-center = CC.product
  pairing .SignedPairing.upper-center = UC.product
  pairing .SignedPairing.center-upper = CU.product
  pairing .SignedPairing.lower-center = LC.product
  pairing .SignedPairing.center-lower = CL.product
  pairing .SignedPairing.upper-lower = UL.product
  pairing .SignedPairing.lower-upper = LU.product
  pairing .SignedPairing.leibniz x y = leibniz x y
    ∙ cong (L._+_ (Bilinear.value LC.product (fst W'.down x) y))
      (sym (sign-trivial T'.lower lower-two odd (Bilinear.value CL.product x (fst V'.down y))))
  pairing .SignedPairing.boundary-left x y = boundary-left x y
    ∙ cong (C._+_ (Bilinear.value CC.product (fst W'.up x) y))
      (sym (sign-trivial T'.center center-two (not odd) (Bilinear.value UL.product x (fst V'.down y))))
  pairing .SignedPairing.boundary-right x y = boundary-right x y
    ∙ cong (C._+_ (Bilinear.value LU.product (fst W'.down x) y))
      (sym (sign-trivial T'.center center-two odd (Bilinear.value CC.product x (fst V'.up y))))

  module OnHomology = FromSigned pairing
