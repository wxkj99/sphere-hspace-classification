{-# OPTIONS --safe #-}
module Hopf.StableRecognitionExactCouple where

-- An exact couple is actual linear maps and their actual exactness.
-- The differential and its kernel/image homology are constructed here.
-- This general algebra can be instantiated over Z for relative homotopy
-- groups; it does not impose exponent two on the D term.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow

record ExactAt {ℓ : Level} {R : Ring ℓ} {A B C : LeftModule R ℓ}
  (f : LeftModuleHom A B) (g : LeftModuleHom B C) : Type ℓ where
  field
    zero : (x : fst A) → fst g (fst f x) ≡ LeftModuleStr.0m (snd C)
    preimage : (y : fst B) → fst g y ≡ LeftModuleStr.0m (snd C)
      → PT.∥ fiber (fst f) y ∥₁

record ExactCouple {ℓ : Level} (R : Ring ℓ) : Type (ℓ-suc ℓ) where
  field
    D E : LeftModule R ℓ
    i : LeftModuleHom D D
    j : LeftModuleHom D E
    k : LeftModuleHom E D
    i-j : ExactAt i j
    j-k : ExactAt j k
    k-i : ExactAt k i

module Page {ℓ : Level} {R : Ring ℓ} (C : ExactCouple R) where
  open ExactCouple C
  private
    module E = LeftModuleStr (snd E)
    module j = IsLeftModuleHom (snd j)

  differential : LeftModuleHom E E
  differential = compLeftModuleHom k j

  differential-square : ∀ x → fst differential (fst differential x) ≡ E.0m
  differential-square x = cong (fst j) (ExactAt.zero j-k (fst k x)) ∙ j.pres0

  window : Window {R = R}
  window .Window.upper = E
  window .Window.center = E
  window .Window.lower = E
  window .Window.up = differential
  window .Window.down = differential
  window .Window.consecutive-zero = differential-square

  module H = Homology window

  j-cycle : LeftModuleHom D H.Cycles.H₁-module
  fst j-cycle x = fst j x , (cong (fst j) (ExactAt.zero j-k x) ∙ j.pres0)
  snd j-cycle .IsLeftModuleHom.pres0 = H.Cycles.cycle-path j.pres0
  snd j-cycle .IsLeftModuleHom.pres+ x y = H.Cycles.cycle-path (j.pres+ x y)
  snd j-cycle .IsLeftModuleHom.pres- x = H.Cycles.cycle-path (j.pres- x)
  snd j-cycle .IsLeftModuleHom.pres⋆ r x = H.Cycles.cycle-path (j.pres⋆ r x)

  j-class : LeftModuleHom D H.H-module
  j-class = compLeftModuleHom j-cycle H.Quotient.class-map
