{-# OPTIONS --safe #-}
module Hopf.MilnorProfileResidues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; isProp≤)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (inj-toℕ; weakenRespToℕ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.MilnorPrefixParity using (Mask)
open import Hopf.MilnorPrefixMasks using (zeroMask)
open import Hopf.MilnorPrefixMaskSingles using (single; single-nonzero; single-injective)

predecessor-bound : ∀ {N} j (i : Fin N) → toℕ (fs i) ≤ j → toℕ (weakenFin i) < j
predecessor-bound j i small = subst (_< j) (sym (weakenRespToℕ i)) small

label : ∀ {N} j (i : Fin N) → toℕ i ≤ j → Mask j N
label {suc N} j fz active = zeroMask j (suc N)
label {suc N} j (fs i) active = single j (weakenFin i) (predecessor-bound j i active)

label-injective : ∀ {N} j (i k : Fin N) (hi : toℕ i ≤ j) (hk : toℕ k ≤ j)
  → label j i hi ≡ label j k hk → i ≡ k
label-injective j fz fz hi hk same = refl
label-injective j fz (fs k) hi hk same = Empty.rec (single-nonzero j (weakenFin k)
  (predecessor-bound j k hk) (sym same))
label-injective j (fs i) fz hi hk same = Empty.rec (single-nonzero j (weakenFin i)
  (predecessor-bound j i hi) same)
label-injective j (fs i) (fs k) hi hk same = cong fs (inj-toℕ
  (sym (weakenRespToℕ i) ∙ cong toℕ
    (single-injective j (weakenFin i) (weakenFin k) (predecessor-bound j i hi) (predecessor-bound j k hk) same)
    ∙ weakenRespToℕ k))

label-proof : ∀ {N} j (i : Fin N) (hi hk : toℕ i ≤ j) → label j i hi ≡ label j i hk
label-proof j i hi hk = cong (label j i) (isProp≤ hi hk)
