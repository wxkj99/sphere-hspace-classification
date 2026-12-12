{-# OPTIONS --safe #-}
module Hopf.StableRecognitionIndexedShiftFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIndexedShift as Shift

repeat : ∀ {ℓ} {R : Ring ℓ} {s} → ℕ → IndexedCouple R s → IndexedCouple R s
repeat zero C = C
repeat (suc n) C = Shift.shift (repeat n C)

D-coordinate : ∀ {ℓ} {R : Ring ℓ} {s} (n : ℕ) (C : IndexedCouple R s) (a k : ℕ)
  → IndexedCouple.D (repeat n C) a k ≡ IndexedCouple.D C (height n a) (height n k)
D-coordinate zero C a k = refl
D-coordinate (suc n) C a k = D-coordinate n C (suc a) (suc k)

E-coordinate : ∀ {ℓ} {R : Ring ℓ} {s} (n : ℕ) (C : IndexedCouple R s) (a k : ℕ)
  → IndexedCouple.E (repeat n C) a k ≡ IndexedCouple.E C (height n a) (height n k)
E-coordinate zero C a k = refl
E-coordinate (suc n) C a k = E-coordinate n C (suc a) (suc k)

compose-equiv : ∀ {ℓ} {R : Ring ℓ} {A B C : LeftModule R ℓ}
  → LeftModuleEquiv A B → LeftModuleEquiv B C → LeftModuleEquiv A C
fst (compose-equiv e f) = compEquiv (fst e) (fst f)
snd (compose-equiv e f) = snd (compLeftModuleHom (fst (fst e) , snd e) (fst (fst f) , snd f))
