{-# OPTIONS --safe #-}
module Hopf.MilnorPrefixMasks where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (false; true; false≢true; true≢false)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no)
open import Hopf.MilnorPrefixParity
open import Hopf.MilnorPolynomialProfileScaling using (twiceFirst)

zeroMask : ∀ m N → Mask m N
zeroMask zero N = tt
zeroMask (suc m) zero = tt
zeroMask (suc m) (suc N) = false , zeroMask m N

discreteMask : ∀ m N → Discrete (Mask m N)
discreteMask zero N tt tt = yes refl
discreteMask (suc m) zero tt tt = yes refl
discreteMask (suc m) (suc N) (false , s) (true , t) = no (λ e → false≢true (cong fst e))
discreteMask (suc m) (suc N) (true , s) (false , t) = no (λ e → true≢false (cong fst e))
discreteMask (suc m) (suc N) (false , s) (false , t) = choose (discreteMask m N s t)
  where
  choose : Dec (s ≡ t) → Dec (Path (Mask (suc m) (suc N)) (false , s) (false , t))
  choose (yes same) = yes (cong (false ,_) same)
  choose (no apart) = no (λ e → apart (cong snd e))
discreteMask (suc m) (suc N) (true , s) (true , t) = choose (discreteMask m N s t)
  where
  choose : Dec (s ≡ t) → Dec (Path (Mask (suc m) (suc N)) (true , s) (true , t))
  choose (yes same) = yes (cong (true ,_) same)
  choose (no apart) = no (λ e → apart (cong snd e))

zero-offset : ∀ m N → offset m (zeroMask m N) ≡ replicate 0
zero-offset zero N = refl
zero-offset (suc m) zero = refl
zero-offset (suc m) (suc N) = cong (0 ∷_) (zero-offset m N)

zero-join : ∀ {N} m (v : Vec ℕ N) → join m v (zeroMask m N) ≡ twiceFirst m v
zero-join {N} m v = join-code m v (zeroMask m N)
  ∙ cong (_+n-vec twiceFirst m v) (zero-offset m N)
  ∙ +n-vec-lid (twiceFirst m v)
