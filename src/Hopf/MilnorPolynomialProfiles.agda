{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialProfiles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; zero-≤; suc-≤-suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.Unit using (tt)
open import Hopf.MilnorDyadicTrajectories using (Bounded)
open import Hopf.MilnorAdmissibleTargets using (repeat)
import Hopf.MilnorFiniteProfiles as Finite
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.StableRecognitionActualCoefficients as Actual

atom : ∀ N → ℕ → V.Vec ℕ N
atom zero c = V.[]
atom (suc N) zero = 0 V.∷ atom N zero
atom (suc N) (suc zero) = 1 V.∷ atom N zero
atom (suc N) (suc (suc c)) = 0 V.∷ atom N (suc c)

atom-zero : ∀ N → atom N 0 ≡ V.replicate 0
atom-zero zero = refl
atom-zero (suc N) = cong (0 V.∷_) (atom-zero N)

atom-finite : ∀ {N} (c : Fin (suc N)) → atom N (toℕ c) ≡ Finite.At.vector N c
atom-finite {N} fz = atom-zero N
atom-finite {suc N} (fs fz) = cong (1 V.∷_) (atom-zero N)
atom-finite {suc N} (fs (fs i)) = cong (0 V.∷_) (atom-finite (fs i))

counting : ∀ N → List ℕ → V.Vec ℕ N
counting N [] = V.replicate 0
counting N (c ∷ cs) = atom N c +n-vec counting N cs

count-finite : ∀ {N} cs → counting N (map toℕ cs) ≡ Finite.At.encode N cs
count-finite {N} [] = refl
count-finite {N} (c ∷ cs) = cong₂ _+n-vec_ (atom-finite c) (count-finite cs)
  ∙ sym (Finite.At.encode-cons N c cs)

private
  bounded-append : ∀ N cs ds → Bounded N cs → Bounded N ds → Bounded N (cs ++ ds)
  bounded-append N [] ds p q = q
  bounded-append N (c ∷ cs) ds (p , ps) q = p , bounded-append N cs ds ps q
  bounded-repeat : ∀ N c r → c ≤ N → Bounded N (repeat r c)
  bounded-repeat N c zero p = tt
  bounded-repeat N c (suc r) p = p , bounded-repeat N c r p
  bounded-suc : ∀ N cs → Bounded N cs → Bounded (suc N) (map suc cs)
  bounded-suc N [] p = tt
  bounded-suc N (c ∷ cs) (p , ps) = suc-≤-suc p , bounded-suc N cs ps

profile-bounded : ∀ {N} (rs : V.Vec ℕ N) → Bounded N (Polynomial.At.profile N rs)
profile-bounded V.[] = tt
profile-bounded {suc N} (r V.∷ rs) = bounded-append (suc N) (repeat r 1)
  (map suc (Polynomial.At.profile N rs))
  (bounded-repeat (suc N) 1 r (suc-≤-suc zero-≤))
  (bounded-suc N (Polynomial.At.profile N rs) (profile-bounded rs))

module At (N : ℕ) where
  open Polynomial.At N

  encoded : List ℕ → P
  encoded cs = monomial (counting N cs)

  represents : ∀ n cs small a → evaluate n (encoded cs) a ≡ Actual.coefficient n cs a
  represents n cs small a = cong (λ v → evaluate n (monomial v) a)
    (sym (cong (counting N) (Finite.BoundedProfile.convert-values N cs small))
      ∙ count-finite (Finite.BoundedProfile.convert N cs small))
    ∙ Finite.BoundedProfile.represents N n cs small a

  multiply : ∀ c cs → encoded (c ∷ cs) ≡ monomial (atom N c) ⊗ encoded cs
  multiply c cs = refl
