{-# OPTIONS --safe #-}
module Hopf.MilnorPrefixDerivativeBlocks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import Cubical.Data.Bool using (Bool; false; true; if_then_else_)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
open import Hopf.MilnorPrefixParity using (Mask; join)
import Hopf.PolynomialGradientParity as Ordinary
import Hopf.MilnorPrefixSquarefree as Squarefree

private
  bit-pack : ∀ k b → Ordinary.bit (Ordinary.pack k b) ≡ b
  bit-pack zero false = refl
  bit-pack zero true = refl
  bit-pack (suc k) b = bit-pack k b

  next-odd : ∀ k → suc (Ordinary.pack k false) ≡ Ordinary.pack k true
  next-odd zero = refl
  next-odd (suc k) = cong (λ t → suc (suc t)) (next-odd k)

module At {ℓ} (A : Type ℓ) (z : A) where
  module O = Ordinary.Ordinary A z
  module S = Squarefree.At A z

  block : ∀ {N} m → (Vec ℕ N → A) → Vec ℕ N → S.Poly m N
  block m f v s = f (join m v s)

  partial : ∀ {N} m (i : Fin N) → toℕ i < m → ∀ f v s
    → O.δ i f (join m v s) ≡ S.∂ m i (block m f v) s
  partial zero i small f v s = Empty.rec (¬-<-zero small)
  partial (suc m) fz small f (k ∷ v) (false , s) =
    cong (λ b → if b then z else f (suc (Ordinary.pack k false) ∷ join m v s)) (bit-pack k false)
    ∙ cong (λ t → f (t ∷ join m v s)) (next-odd k)
  partial (suc m) fz small f (k ∷ v) (true , s) =
    cong (λ b → if b then z else f (suc (Ordinary.pack k true) ∷ join m v s)) (bit-pack k true)
  partial (suc m) (fs i) small f (k ∷ v) (b , s) =
    partial m i (pred-≤-pred small) (λ w → f (Ordinary.pack k b ∷ w)) v s

  mixed : ∀ {N} m (i k : Fin N) → toℕ i < m → toℕ k < m → ∀ f v s
    → O.δ i (O.δ k f) (join m v s) ≡ S.∂ m i (S.∂ m k (block m f v)) s
  mixed m i k si sk f v s = partial m i si (O.δ k f) v s
    ∙ cong (λ p → S.∂ m i p s) (funExt (partial m k sk f v))
