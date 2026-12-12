{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionIntegralSignCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Algebra.Group using (Group; GroupStr)
open import Cubical.Algebra.Module using (LeftModuleHom; IsLeftModuleHom)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLoopSignHomotopy as Signs

xor : Bool → Bool → Bool
xor false b = b
xor true b = not b

compose : (a b : Bool) (G : Group ℓ-zero) (x : fst G)
  → Sign.sign a G (Sign.sign b G x) ≡ Sign.sign (xor a b) G x
compose false b G x = refl
compose true false G x = refl
compose true true G x = Signs.involutive true G x

negate : (b : Bool) (G : Group ℓ-zero) (x : fst G)
  → GroupStr.inv (snd G) (Sign.sign b G x) ≡ Sign.sign (not b) G x
negate false G x = refl
negate true G x = Signs.involutive true G x

module Maps (X Y : Pointed₀) (n m : ℕ) where
  linear : (f : LeftModuleHom (Integral.π-module X n) (Integral.π-module Y m))
    (b : Bool) (x : fst (πGr (suc n) X))
    → fst f (Sign.sign b (πGr (suc n) X) x)
      ≡ Sign.sign b (πGr (suc m) Y) (fst f x)
  linear f false x = refl
  linear f true x = IsLeftModuleHom.pres- (snd f) x

  solve : (e : LinearIso (Integral.π-module X n) (Integral.π-module Y m))
    (b : Bool) (x : fst (πGr (suc n) X)) (y : fst (πGr (suc m) Y))
    → y ≡ Sign.sign b (πGr (suc m) Y) (fst (LinearIso.forward e) x)
    → x ≡ Sign.sign b (πGr (suc n) X) (fst (LinearIso.backward e) y)
  solve e b x y equation = sym (LinearIso.retract e x)
    ∙ cong (fst (LinearIso.backward e))
      (sym (cong (Sign.sign b (πGr (suc m) Y)) equation
        ∙ Signs.involutive b (πGr (suc m) Y) (fst (LinearIso.forward e) x)))
    ∙ backward b y
    where
    backward : (b : Bool) (y : fst (πGr (suc m) Y))
      → fst (LinearIso.backward e) (Sign.sign b (πGr (suc m) Y) y)
        ≡ Sign.sign b (πGr (suc n) X) (fst (LinearIso.backward e) y)
    backward false y = refl
    backward true y = IsLeftModuleHom.pres- (snd (LinearIso.backward e)) y
