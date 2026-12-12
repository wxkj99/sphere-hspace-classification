{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondMasks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Bool using (false; true; false≢true; true≢false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Vec.Base using (Vec; _∷_)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (inj-toℕ; weakenRespToℕ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.MilnorPrefixParity using (Mask; offset)
open import Hopf.MilnorPrefixMasks using (zeroMask; zero-offset)
open import Hopf.MilnorPrefixMaskSingles using (single; offset-single; single-nonzero; single-injective)
open import Hopf.MilnorProfileResidues using (label; predecessor-bound)
open import Hopf.MilnorFiniteProfiles using (unitVec)

two : ∀ {N} m (i j : Fin N) → toℕ i < m → toℕ j < m → toℕ i < toℕ j → Mask m N
two zero i j hi hj order = Empty.rec (¬-<-zero hi)
two (suc m) i fz hi hj order = Empty.rec (¬-<-zero order)
two (suc m) fz (fs j) hi hj order = true , single m j (pred-≤-pred hj)
two (suc m) (fs i) (fs j) hi hj order = false ,
  two m i j (pred-≤-pred hi) (pred-≤-pred hj) (pred-≤-pred order)

two-nonzero : ∀ {N} m (i j : Fin N) hi hj order
  → ¬ (two m i j hi hj order ≡ zeroMask m N)
two-nonzero zero i j hi hj order same = Empty.rec (¬-<-zero hi)
two-nonzero (suc m) i fz hi hj order same = Empty.rec (¬-<-zero order)
two-nonzero (suc m) fz (fs j) hi hj order same = true≢false (cong fst same)
two-nonzero (suc m) (fs i) (fs j) hi hj order same =
  two-nonzero m i j (pred-≤-pred hi) (pred-≤-pred hj) (pred-≤-pred order) (cong snd same)

two-not-single : ∀ {N} m (i j k : Fin N) hi hj hk order
  → ¬ (two m i j hi hj order ≡ single m k hk)
two-not-single zero i j k hi hj hk order same = Empty.rec (¬-<-zero hi)
two-not-single (suc m) i fz k hi hj hk order same = Empty.rec (¬-<-zero order)
two-not-single (suc m) fz (fs j) fz hi hj hk order same =
  single-nonzero m j (pred-≤-pred hj) (cong snd same)
two-not-single (suc m) fz (fs j) (fs k) hi hj hk order same = true≢false (cong fst same)
two-not-single (suc m) (fs i) (fs j) fz hi hj hk order same = false≢true (cong fst same)
two-not-single (suc m) (fs i) (fs j) (fs k) hi hj hk order same =
  two-not-single m i j k (pred-≤-pred hi) (pred-≤-pred hj) (pred-≤-pred hk)
    (pred-≤-pred order) (cong snd same)

two-injective : ∀ {N} m (i j r s : Fin N) hi hj hr hs ij rs
  → two m i j hi hj ij ≡ two m r s hr hs rs → (i ≡ r) × (j ≡ s)
two-injective zero i j r s hi hj hr hs ij rs same = Empty.rec (¬-<-zero hi)
two-injective (suc m) i fz r s hi hj hr hs ij rs same = Empty.rec (¬-<-zero ij)
two-injective (suc m) i (fs j) r fz hi hj hr hs ij rs same = Empty.rec (¬-<-zero rs)
two-injective (suc m) fz (fs j) fz (fs s) hi hj hr hs ij rs same = refl ,
  cong fs (single-injective m j s (pred-≤-pred hj) (pred-≤-pred hs) (cong snd same))
two-injective (suc m) fz (fs j) (fs r) (fs s) hi hj hr hs ij rs same =
  Empty.rec (true≢false (cong fst same))
two-injective (suc m) (fs i) (fs j) fz (fs s) hi hj hr hs ij rs same =
  Empty.rec (false≢true (cong fst same))
two-injective (suc m) (fs i) (fs j) (fs r) (fs s) hi hj hr hs ij rs same =
  cong fs (fst pair) , cong fs (snd pair)
  where
  pair : (i ≡ r) × (j ≡ s)
  pair = two-injective m i j r s (pred-≤-pred hi) (pred-≤-pred hj)
    (pred-≤-pred hr) (pred-≤-pred hs) (pred-≤-pred ij) (pred-≤-pred rs) (cong snd same)

two-offset : ∀ {N} m (i j : Fin N) hi hj order
  → offset m (two m i j hi hj order) ≡ unitVec i +n-vec unitVec j
two-offset zero i j hi hj order = Empty.rec (¬-<-zero hi)
two-offset (suc m) i fz hi hj order = Empty.rec (¬-<-zero order)
two-offset (suc m) fz (fs j) hi hj order = cong (1 ∷_)
  (offset-single m j (pred-≤-pred hj) ∙ sym (+n-vec-lid (unitVec j)))
two-offset (suc m) (fs i) (fs j) hi hj order = cong (0 ∷_)
  (two-offset m i j (pred-≤-pred hi) (pred-≤-pred hj) (pred-≤-pred order))

private
  weaken-order : ∀ {N} (i j : Fin N) → toℕ i < toℕ j → toℕ (weakenFin i) < toℕ (weakenFin j)
  weaken-order i j order = subst2 _<_ (sym (weakenRespToℕ i)) (sym (weakenRespToℕ j)) order

  weaken-injective : ∀ {N} (i j : Fin N) → weakenFin i ≡ weakenFin j → i ≡ j
  weaken-injective i j same = inj-toℕ
    (sym (weakenRespToℕ i) ∙ cong toℕ same ∙ weakenRespToℕ j)

-- Weights are 1,y₁,...,y_m. An ordered pair of different weights has
-- either one or two nonzero bits, and these labels are all distinct.
pair-label : ∀ {N} m (i j : Fin N) → toℕ i ≤ m → toℕ j ≤ m → toℕ i < toℕ j → Mask m N
pair-label m i fz hi hj order = Empty.rec (¬-<-zero order)
pair-label m fz (fs j) hi hj order = single m (weakenFin j) (predecessor-bound m j hj)
pair-label m (fs i) (fs j) hi hj order = two m (weakenFin i) (weakenFin j)
  (predecessor-bound m i hi) (predecessor-bound m j hj) (weaken-order i j (pred-≤-pred order))

pair-nonzero : ∀ {N} m (i j : Fin N) hi hj order
  → ¬ (pair-label m i j hi hj order ≡ zeroMask m N)
pair-nonzero m i fz hi hj order same = Empty.rec (¬-<-zero order)
pair-nonzero m fz (fs j) hi hj order = single-nonzero m (weakenFin j) (predecessor-bound m j hj)
pair-nonzero m (fs i) (fs j) hi hj order = two-nonzero m (weakenFin i) (weakenFin j)
  (predecessor-bound m i hi) (predecessor-bound m j hj) (weaken-order i j (pred-≤-pred order))

pair-injective : ∀ {N} m (i j r s : Fin N) hi hj hr hs ij rs
  → pair-label m i j hi hj ij ≡ pair-label m r s hr hs rs → (i ≡ r) × (j ≡ s)
pair-injective m i fz r s hi hj hr hs ij rs same = Empty.rec (¬-<-zero ij)
pair-injective m i (fs j) r fz hi hj hr hs ij rs same = Empty.rec (¬-<-zero rs)
pair-injective m fz (fs j) fz (fs s) hi hj hr hs ij rs same = refl , cong fs
  (weaken-injective j s (single-injective m (weakenFin j) (weakenFin s)
    (predecessor-bound m j hj) (predecessor-bound m s hs) same))
pair-injective m fz (fs j) (fs r) (fs s) hi hj hr hs ij rs same = Empty.rec
  (two-not-single m (weakenFin r) (weakenFin s) (weakenFin j)
    (predecessor-bound m r hr) (predecessor-bound m s hs) (predecessor-bound m j hj)
    (weaken-order r s (pred-≤-pred rs)) (sym same))
pair-injective m (fs i) (fs j) fz (fs s) hi hj hr hs ij rs same = Empty.rec
  (two-not-single m (weakenFin i) (weakenFin j) (weakenFin s)
    (predecessor-bound m i hi) (predecessor-bound m j hj) (predecessor-bound m s hs)
    (weaken-order i j (pred-≤-pred ij)) same)
pair-injective m (fs i) (fs j) (fs r) (fs s) hi hj hr hs ij rs same =
  cong fs (weaken-injective i r (fst pair)) , cong fs (weaken-injective j s (snd pair))
  where
  pair : (weakenFin i ≡ weakenFin r) × (weakenFin j ≡ weakenFin s)
  pair = two-injective m (weakenFin i) (weakenFin j) (weakenFin r) (weakenFin s)
    (predecessor-bound m i hi) (predecessor-bound m j hj)
    (predecessor-bound m r hr) (predecessor-bound m s hs)
    (weaken-order i j (pred-≤-pred ij)) (weaken-order r s (pred-≤-pred rs)) same

pair-offset : ∀ {N} m (i j : Fin N) hi hj order
  → offset m (pair-label m i j hi hj order) ≡ offset m (label m i hi) +n-vec offset m (label m j hj)
pair-offset m i fz hi hj order = Empty.rec (¬-<-zero order)
pair-offset {suc N} m fz (fs j) hi hj order = offset-single m (weakenFin j) (predecessor-bound m j hj)
  ∙ sym (cong₂ _+n-vec_ (zero-offset m (suc N))
      (offset-single m (weakenFin j) (predecessor-bound m j hj))
    ∙ +n-vec-lid (unitVec (weakenFin j)))
pair-offset m (fs i) (fs j) hi hj order =
  two-offset m (weakenFin i) (weakenFin j) (predecessor-bound m i hi) (predecessor-bound m j hj)
    (weaken-order i j (pred-≤-pred order))
  ∙ sym (cong₂ _+n-vec_ (offset-single m (weakenFin i) (predecessor-bound m i hi))
    (offset-single m (weakenFin j) (predecessor-bound m j hj)))
