{-# OPTIONS --safe #-}
module Hopf.MilnorPrefixParity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; ≤<-trans; ≤SumLeft; ≤-suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate; head)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
import Hopf.PolynomialGradientParity as Parity
open Parity using (half; bit; pack)
open import Hopf.MilnorPolynomialProfileScaling using (twiceFirst)
open import Hopf.MilnorPolynomialBox using (Small)

Mask : ℕ → ℕ → Type
Mask zero N = Unit
Mask (suc m) zero = Unit
Mask (suc m) (suc N) = Bool × Mask m N

halves : ∀ {N} → ℕ → Vec ℕ N → Vec ℕ N
halves zero v = v
halves (suc m) [] = []
halves (suc m) (k ∷ v) = half k ∷ halves m v

bits : ∀ {N} (m : ℕ) → Vec ℕ N → Mask m N
bits zero v = tt
bits (suc m) [] = tt
bits (suc m) (k ∷ v) = bit k , bits m v

join : ∀ {N} (m : ℕ) → Vec ℕ N → Mask m N → Vec ℕ N
join zero v s = v
join (suc m) [] s = []
join (suc m) (k ∷ v) (b , s) = pack k b ∷ join m v s

private
  half-pack : ∀ k b → half (pack k b) ≡ k
  half-pack k b = cong head (Parity.half-join (k ∷ []) (b ∷ []))
  bit-pack : ∀ k b → bit (pack k b) ≡ b
  bit-pack k b = cong head (Parity.bit-join (k ∷ []) (b ∷ []))
  pack-split : ∀ k → pack (half k) (bit k) ≡ k
  pack-split k = cong head (Parity.join-split (k ∷ []))

halves-join : ∀ {N} m (v : Vec ℕ N) s → halves m (join m v s) ≡ v
halves-join zero v s = refl
halves-join (suc m) [] s = refl
halves-join (suc m) (k ∷ v) (b , s) = cong₂ _∷_ (half-pack k b) (halves-join m v s)

bits-join : ∀ {N} m (v : Vec ℕ N) s → bits m (join m v s) ≡ s
bits-join zero v tt = refl
bits-join (suc m) [] tt = refl
bits-join (suc m) (k ∷ v) (b , s) = cong₂ _,_ (bit-pack k b) (bits-join m v s)

join-split : ∀ {N} m (v : Vec ℕ N) → join m (halves m v) (bits m v) ≡ v
join-split zero v = refl
join-split (suc m) [] = refl
join-split (suc m) (k ∷ v) = cong₂ _∷_ (pack-split k) (join-split m v)

join-injective : ∀ {N} m (s : Mask m N) v w → join m v s ≡ join m w s → v ≡ w
join-injective m s v w same = sym (halves-join m v s) ∙ cong (halves m) same ∙ halves-join m w s

mask-injective : ∀ {N} m (v w : Vec ℕ N) s t → join m v s ≡ join m w t → s ≡ t
mask-injective m v w s t same = sym (bits-join m v s) ∙ cong (bits m) same ∙ bits-join m w t

offset : ∀ {N} (m : ℕ) → Mask m N → Vec ℕ N
offset zero s = replicate 0
offset {zero} (suc m) s = []
offset {suc N} (suc m) (false , s) = 0 ∷ offset m s
offset {suc N} (suc m) (true , s) = 1 ∷ offset m s

private
  even-pack : ∀ k → pack k false ≡ k + k
  even-pack zero = refl
  even-pack (suc k) = cong (λ n → suc (suc n)) (even-pack k) ∙ sym (cong suc (+-suc k k))
  odd-pack : ∀ k → pack k true ≡ suc (k + k)
  odd-pack zero = refl
  odd-pack (suc k) = cong (λ n → suc (suc n)) (odd-pack k)
    ∙ sym (cong (λ n → suc (suc n)) (+-suc k k))

join-code : ∀ {N} m (v : Vec ℕ N) s → join m v s ≡ offset m s +n-vec twiceFirst m v
join-code zero v s = sym (+n-vec-lid v)
join-code (suc m) [] s = refl
join-code (suc m) (k ∷ v) (false , s) = cong₂ _∷_ (even-pack k) (join-code m v s)
join-code (suc m) (k ∷ v) (true , s) = cong₂ _∷_ (odd-pack k) (join-code m v s)

private
  pack-larger : ∀ k b → k ≤ pack k b
  pack-larger k false = subst (k ≤_) (sym (even-pack k)) ≤SumLeft
  pack-larger k true = subst (k ≤_) (sym (odd-pack k)) (≤-suc ≤SumLeft)

-- Prefix parity extraction never enlarges a support box. This is the
-- finite-support fact used to realize each squarefree coefficient block.
join-small : ∀ {N b} m (v : Vec ℕ N) s → Small b (join m v s) → Small b v
join-small zero v s small = small
join-small (suc m) [] s small = small
join-small (suc m) (k ∷ v) (flag , s) (small , rest) =
  ≤<-trans (pack-larger k flag) small , join-small m v s rest
