{-# OPTIONS --safe #-}
module Hopf.MilnorPrefixSquarefree where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; zero-<suc; suc-≤-suc; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Bool using (Bool; false; true; if_then_else_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (injSucFin; snotz)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Hopf.MilnorPrefixParity using (Mask)
open import Hopf.MilnorPrefixMasks using (zeroMask; discreteMask)
open import Hopf.MilnorPrefixMaskSingles using (single; single-proof)

prepend : ∀ {m N} → Bool → Mask m N → Mask (suc m) (suc N)
prepend b s = b , s

module At {ℓ} (A : Type ℓ) (z : A) where
  Poly : ℕ → ℕ → Type ℓ
  Poly m N = Mask m N → A

  allFalse : ∀ m N → Mask m N → Bool
  allFalse zero N s = true
  allFalse (suc m) zero s = true
  allFalse (suc m) (suc N) (false , s) = allFalse m N s
  allFalse (suc m) (suc N) (true , s) = false

  constant : ∀ m N → A → Poly m N
  constant m N a s = if allFalse m N s then a else z

  ∂ : ∀ {N} m → Fin N → Poly m N → Poly m N
  ∂ zero i f s = z
  ∂ (suc m) fz f (false , s) = f (true , s)
  ∂ (suc m) fz f (true , s) = z
  ∂ (suc m) (fs i) f (b , s) = ∂ m i (λ t → f (b , t)) s

  linearPart : ∀ m N → Poly m N → Poly m N
  linearPart zero N f s = f s
  linearPart (suc m) zero f s = f s
  linearPart (suc m) (suc N) f (false , s) = linearPart m N (λ t → f (false , t)) s
  linearPart (suc m) (suc N) f (true , s) = constant m N (f (true , zeroMask m N)) s

  MixedZero : ∀ {N} m → Poly m N → Type ℓ
  MixedZero {N} m f = (i k : Fin N) → toℕ i < m → toℕ k < m → ¬ (i ≡ k)
    → ∀ s → ∂ m i (∂ m k f) s ≡ z

  constant-if-flat : ∀ m N (f : Poly m N)
    → ((i : Fin N) → toℕ i < m → ∀ s → ∂ m i f s ≡ z)
    → ∀ s → constant m N (f (zeroMask m N)) s ≡ f s
  constant-if-flat zero N f flat tt = refl
  constant-if-flat (suc m) zero f flat tt = refl
  constant-if-flat (suc m) (suc N) f flat (false , s) = constant-if-flat m N (λ t → f (false , t))
    (λ i small t → flat (fs i) (suc-≤-suc small) (false , t)) s
  constant-if-flat (suc m) (suc N) f flat (true , s) = sym (flat fz zero-<suc (false , s))

  removes-higher-support : ∀ m N (f : Poly m N) → MixedZero m f → ∀ s → linearPart m N f s ≡ f s
  removes-higher-support zero N f mixed s = refl
  removes-higher-support (suc m) zero f mixed s = refl
  removes-higher-support (suc m) (suc N) f mixed (false , s) = removes-higher-support m N (λ t → f (false , t))
    (λ i k si sk ne t → mixed (fs i) (fs k) (suc-≤-suc si) (suc-≤-suc sk)
      (λ same → ne (injSucFin same)) (false , t)) s
  removes-higher-support (suc m) (suc N) f mixed (true , s) = constant-if-flat m N (λ t → f (true , t))
    (λ i small t → mixed (fs i) fz (suc-≤-suc small) zero-<suc snotz (false , t)) s

  constant-other : ∀ m N a s → ¬ (s ≡ zeroMask m N) → constant m N a s ≡ z
  constant-other zero N a tt apart = Empty.rec (apart refl)
  constant-other (suc m) zero a tt apart = Empty.rec (apart refl)
  constant-other (suc m) (suc N) a (false , s) apart = constant-other m N a s
    (λ same → apart (cong (false ,_) same))
  constant-other (suc m) (suc N) a (true , s) apart = refl

  linearPart-zero : ∀ m N (f : Poly m N) s → ¬ (s ≡ zeroMask m N)
    → ((i : Fin N) (small : toℕ i < m) → ¬ (s ≡ single m i small))
    → linearPart m N f s ≡ z
  linearPart-zero zero N f tt nonempty absent = Empty.rec (nonempty refl)
  linearPart-zero (suc m) zero f tt nonempty absent = Empty.rec (nonempty refl)
  linearPart-zero (suc m) (suc N) f (false , s) nonempty absent = linearPart-zero m N (λ t → f (false , t)) s
    (λ same → nonempty (cong (false ,_) same))
    (λ i small same → absent (fs i) (suc-≤-suc small)
      (cong (prepend {m} {N} false)
        (same ∙ single-proof m i small (pred-≤-pred (suc-≤-suc small)))))
  linearPart-zero (suc m) (suc N) f (true , s) nonempty absent = constant-other m N (f (true , zeroMask m N)) s
    (λ same → absent fz zero-<suc (cong (true ,_) same))

  sparse : ∀ m N (f : Poly m N) → MixedZero m f → ∀ s → ¬ (s ≡ zeroMask m N)
    → ((i : Fin N) (small : toℕ i < m) → ¬ (s ≡ single m i small)) → f s ≡ z
  sparse m N f mixed s nonempty absent = sym (removes-higher-support m N f mixed s)
    ∙ linearPart-zero m N f s nonempty absent
