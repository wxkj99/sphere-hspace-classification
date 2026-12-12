{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionDerivedExponentTwo where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleImage
open import Hopf.StableRecognitionIndexedCouple
open import Hopf.StableRecognitionBilinear

ExponentTwo : ∀ {ℓ} {R : Ring ℓ} → LeftModule R ℓ → Type ℓ
ExponentTwo A = (x : fst A) → LeftModuleStr._+_ (snd A) x x ≡ LeftModuleStr.0m (snd A)

from-contractible : ∀ {ℓ} {R : Ring ℓ} (A : LeftModule R ℓ) → isContr (fst A) → ExponentTwo A
from-contractible A small x = isContr→isProp small _ _

image-inherits : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ} (f : LeftModuleHom A B)
  → ExponentTwo B → ExponentTwo (Image.image-module f)
image-inherits f two x = Image.path f (two (fst x))

homology-inherits : ∀ {ℓ} {R : Ring ℓ} (W : Window {R = R})
  → ExponentTwo (Window.center W) → ExponentTwo (Homology.H-module W)
homology-inherits W two = SQ.elimProp (λ _ → SQ.squash/ _ _)
  (λ x → cong H.cycle-class (H.Cycles.cycle-path (two (fst x))))
  where
  module H = Homology W

sign-trivial : ∀ {ℓ} {R : Ring ℓ} (A : LeftModule R ℓ) → ExponentTwo A
  → (negative : Bool) (x : fst A) → fst (sign negative A) x ≡ x
sign-trivial A two false x = refl
sign-trivial A two true x = GroupTheory.·CancelR (LeftModule→Group A) x
  (LeftModuleStr.+InvL (snd A) x ∙ sym (two x))

module Pages {ℓ : Level} {R : Ring ℓ} (C : IndexedCouple R zero)
  (initial : (a k : ℕ) → ExponentTwo (IndexedCouple.E C a k)) where

  all-pages : (s a k : ℕ) → ExponentTwo (IndexedCouple.E (iterate s C) a k)
  all-pages zero = initial
  all-pages (suc s) a k = homology-inherits (At.window (iterate s C) a k)
    (all-pages s (suc (s + a)) (suc k))
