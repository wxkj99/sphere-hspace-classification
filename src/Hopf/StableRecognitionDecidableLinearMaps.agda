{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDecidableLinearMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary
open import Cubical.Data.Empty using (rec)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module

choose : ∀ {ℓ ℓ'} {R : Ring ℓ} {A B : LeftModule R ℓ} {P : Type ℓ'}
  → Dec P → (P → LeftModuleHom A B) → LeftModuleHom A B → LeftModuleHom A B
choose (yes p) positive negative = positive p
choose (no _) positive negative = negative

on-witness : ∀ {ℓ ℓ'} {R : Ring ℓ} {A B : LeftModule R ℓ} {P : Type ℓ'}
  (prop : isProp P) (decision : Dec P) (positive : P → LeftModuleHom A B) (negative : LeftModuleHom A B)
  (p : P) (x : fst A) → fst (choose decision positive negative) x ≡ fst (positive p) x
on-witness prop (yes q) positive negative p x = cong (λ r → fst (positive r) x) (prop q p)
on-witness prop (no bad) positive negative p x = rec (bad p)
