{-# OPTIONS --safe #-}
module Hopf.MilnorPrefixMaskSingles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; pred-≤-pred; ¬-<-zero; isProp≤)
open import Cubical.Data.Bool using (false; true; true≢false; false≢true)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Vec.Base using (Vec; _∷_)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.MilnorPrefixParity using (Mask; offset)
open import Hopf.MilnorPrefixMasks using (zeroMask; zero-offset)
open import Hopf.MilnorFiniteProfiles using (unitVec)

single : ∀ {N} m (i : Fin N) → toℕ i < m → Mask m N
single zero i active = Empty.rec (¬-<-zero active)
single {suc N} (suc m) fz active = true , zeroMask m N
single {suc N} (suc m) (fs i) active = false , single m i (pred-≤-pred active)

offset-single : ∀ {N} m (i : Fin N) (active : toℕ i < m) → offset m (single m i active) ≡ unitVec i
offset-single zero i active = Empty.rec (¬-<-zero active)
offset-single {suc N} (suc m) fz active = cong (1 ∷_) (zero-offset m N)
offset-single {suc N} (suc m) (fs i) active = cong (0 ∷_) (offset-single m i (pred-≤-pred active))

single-nonzero : ∀ {N} m (i : Fin N) (active : toℕ i < m) → ¬ (single m i active ≡ zeroMask m N)
single-nonzero zero i active same = Empty.rec (¬-<-zero active)
single-nonzero (suc m) fz active same = true≢false (cong fst same)
single-nonzero (suc m) (fs i) active same = single-nonzero m i (pred-≤-pred active) (cong snd same)

single-injective : ∀ {N} m (i j : Fin N) (hi : toℕ i < m) (hj : toℕ j < m)
  → single m i hi ≡ single m j hj → i ≡ j
single-injective zero i j hi hj same = Empty.rec (¬-<-zero hi)
single-injective (suc m) fz fz hi hj same = refl
single-injective (suc m) fz (fs j) hi hj same = Empty.rec (true≢false (cong fst same))
single-injective (suc m) (fs i) fz hi hj same = Empty.rec (false≢true (cong fst same))
single-injective (suc m) (fs i) (fs j) hi hj same = cong fs
  (single-injective m i j (pred-≤-pred hi) (pred-≤-pred hj) (cong snd same))

single-proof : ∀ {N} m (i : Fin N) (hi hj : toℕ i < m) → single m i hi ≡ single m i hj
single-proof m i hi hj = cong (single m i) (isProp≤ hi hj)

Active : ℕ → ℕ → Type
Active m N = Σ[ i ∈ Fin N ] (toℕ i < m)

single-active : ∀ {m N} → Active m N → Mask m N
single-active {m} (i , active) = single m i active

active-injective : ∀ {m N} (i j : Active m N) → single-active i ≡ single-active j → i ≡ j
active-injective {m} i j same = Σ≡Prop (λ _ → isProp≤)
  (single-injective m (fst i) (fst j) (snd i) (snd j) same)
