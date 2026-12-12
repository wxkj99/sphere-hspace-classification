{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLoopSignHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
import Cubical.Algebra.Group.Properties as Groups
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionLoopSigns as Loops
import Hopf.StableRecognitionLESBasicSign as Sign

looped : (b : Bool) (n : ℕ) (X : Pointed₀)
  → Ω^→ (suc n) (Loops.signed b X)
    ≡ Loops.signed b ((Ω^ n) (Ω X))
looped b zero X = Loops.loop-signed b X
looped b (suc n) X = cong Ω→ (looped b n X)
  ∙ Loops.loop-signed b ((Ω^ n) (Ω X))

homotopy : (b : Bool) (n : ℕ) (X : Pointed₀)
  (x : fst (πGr n (Ω X)))
  → fst (πHom n (Loops.signed b X)) x ≡ Sign.sign b (πGr n (Ω X)) x
homotopy b n X = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (looped b n X)) p)
    ∙ Sign.truncate-sign b n (Ω X) p)

homomorphic : (b : Bool) {G H : Group ℓ-zero} (f : GroupHom G H) (x : fst G)
  → fst f (Sign.sign b G x) ≡ Sign.sign b H (fst f x)
homomorphic false f x = refl
homomorphic true f x = IsGroupHom.presinv (snd f) x

involutive : (b : Bool) (G : Group ℓ-zero) (x : fst G)
  → Sign.sign b G (Sign.sign b G x) ≡ x
involutive false G x = refl
involutive true G x = Groups.GroupTheory.invInv G x
