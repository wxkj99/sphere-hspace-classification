{-# OPTIONS --safe #-}
module Hopf.MilnorPrefixEvenSeries where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; zero-<suc; suc-≤-suc)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import Cubical.Data.Bool using (Bool; false; true; false≢true; if_then_else_)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Hopf.PolynomialGradientParity as Gradient
open import Hopf.MilnorPrefixParity using (Mask; bits)
open import Hopf.MilnorPrefixMasks using (zeroMask)

module G = Gradient.Ordinary Bool false

Flat : ∀ {N} → ℕ → (Vec ℕ N → Bool) → Type
Flat {N} m f = (i : Fin N) → toℕ i < m → ∀ v → G.δ i f v ≡ false

private
  previous : ∀ k → Gradient.bit (suc k) ≡ true → Gradient.bit k ≡ false
  previous zero same = refl
  previous (suc zero) same = Empty.rec (false≢true same)
  previous (suc (suc k)) same = previous k same

  odd-head : ∀ {N} (f : Vec ℕ (suc N) → Bool) → (∀ v → G.δ fz f v ≡ false)
    → ∀ k v → Gradient.bit k ≡ true → f (k ∷ v) ≡ false
  odd-head f flat zero v same = Empty.rec (false≢true same)
  odd-head f flat (suc k) v same = sym (cong
    (λ b → if b then false else f (suc k ∷ v)) (previous k same)) ∙ flat (k ∷ v)

nonzero-mask : ∀ {N} m (f : Vec ℕ N → Bool) → Flat m f → ∀ v
  → ¬ (bits m v ≡ zeroMask m N) → f v ≡ false
nonzero-mask zero f flat v apart = Empty.rec (apart refl)
nonzero-mask (suc m) f flat [] apart = Empty.rec (apart refl)
nonzero-mask {suc N} (suc m) f flat (k ∷ v) apart = choose (Gradient.bit k) refl
  where
  choose : ∀ b → Gradient.bit k ≡ b → f (k ∷ v) ≡ false
  choose true same = odd-head f (flat fz zero-<suc) k v same
  choose false same = nonzero-mask m (λ w → f (k ∷ w))
    (λ i low w → flat (fs i) (suc-≤-suc low) (k ∷ w)) v
    (λ tail-zero → apart (cong₂ _,_ same tail-zero))
