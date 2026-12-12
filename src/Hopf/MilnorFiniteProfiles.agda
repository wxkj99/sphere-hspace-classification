{-# OPTIONS --safe #-}
module Hopf.MilnorFiniteProfiles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (fromℕ'; toFromId')
open import Cubical.Algebra.CommRing
open import Hopf.MilnorDyadicTrajectories using (Bounded)
open import Hopf.MilnorAdmissibleTargets using (repeat)
open import Hopf.MilnorProfilePermutation
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.StableRecognitionActualCoefficients as Actual

bump : ∀ {N} → Fin N → V.Vec ℕ N → V.Vec ℕ N
bump fz (r V.∷ rs) = suc r V.∷ rs
bump (fs i) (r V.∷ rs) = r V.∷ bump i rs

unitVec : ∀ {N} → Fin N → V.Vec ℕ N
unitVec fz = 1 V.∷ V.replicate 0
unitVec (fs i) = 0 V.∷ unitVec i

bump-unit : ∀ {N} (i : Fin N) rs → bump i rs ≡ unitVec i +n-vec rs
bump-unit fz (r V.∷ rs) = cong (suc r V.∷_) (sym (+n-vec-lid rs))
bump-unit (fs i) (r V.∷ rs) = cong (r V.∷_) (bump-unit i rs)

bump-add : ∀ {N} (i : Fin N) rs ss → bump i (rs +n-vec ss) ≡ bump i rs +n-vec ss
bump-add fz (r V.∷ rs) (s V.∷ ss) = refl
bump-add (fs i) (r V.∷ rs) (s V.∷ ss) = cong (_ V.∷_) (bump-add i rs ss)

module At (N : ℕ) where
  open Polynomial.At N
  H = Fin (suc N)

  vector : H → Mon
  vector fz = V.replicate 0
  vector (fs i) = unitVec i

  encode : List H → Mon
  encode [] = V.replicate 0
  encode (fz ∷ cs) = encode cs
  encode (fs i ∷ cs) = bump i (encode cs)

  encode-cons : ∀ c cs → encode (c ∷ cs) ≡ vector c +n-vec encode cs
  encode-cons fz cs = sym (+n-vec-lid (encode cs))
  encode-cons (fs i) cs = bump-unit i (encode cs)

  encode-append : ∀ cs ds → encode (cs ++ ds) ≡ encode cs +n-vec encode ds
  encode-append [] ds = sym (+n-vec-lid (encode ds))
  encode-append (fz ∷ cs) ds = encode-append cs ds
  encode-append (fs i ∷ cs) ds = cong (bump i) (encode-append cs ds)
    ∙ bump-add i (encode cs) (encode ds)

private
  zero-profile : ∀ N → Polynomial.At.profile N (V.replicate 0) ≡ []
  zero-profile zero = refl
  zero-profile (suc N) = cong (map suc) (zero-profile N)

  bump-profile : ∀ {N} (i : Fin N) rs → Perm (Polynomial.At.profile N (bump i rs))
    (suc (toℕ i) ∷ Polynomial.At.profile N rs)
  bump-profile fz (r V.∷ rs) = prefl
  bump-profile (fs i) (r V.∷ rs) = ptrans
    (pprefix (repeat r 1) (pmap suc (bump-profile i rs)))
    (move (suc (suc (toℕ i))) (repeat r 1) (map suc (Polynomial.At.profile _ rs)))

module Interpretation (N : ℕ) where
  open Polynomial.At N
  open At N

  normalize : ∀ cs → Equivalent (profile (encode cs)) (map toℕ cs)
  normalize [] = equivalent-path (zero-profile N)
  normalize (fz ∷ cs) w ps = normalize cs w ps ∙ sym (equivalent-zero (map toℕ cs) w ps)
  normalize (fs i ∷ cs) = equivalent-trans (permutes (bump-profile i (encode cs)))
    (equivalent-cons (suc (toℕ i)) (normalize cs))

  opaque
    represents : ∀ n cs a → evaluate n (monomial (encode cs)) a ≡ Actual.coefficient n (map toℕ cs) a
    represents n cs = actual n (profile (encode cs)) (map toℕ cs) (normalize cs)

module BoundedProfile (N : ℕ) where
  open At N

  convert : ∀ cs → Bounded N cs → List H
  convert [] small = []
  convert (c ∷ cs) (small , rest) = fromℕ' (suc N) c (suc-≤-suc small) ∷ convert cs rest

  convert-values : ∀ cs small → map toℕ (convert cs small) ≡ cs
  convert-values [] small = refl
  convert-values (c ∷ cs) (small , rest) = cong₂ _∷_
    (toFromId' (suc N) c (suc-≤-suc small)) (convert-values cs rest)

  represents : ∀ n cs small a → Polynomial.At.evaluate N n
    (Polynomial.At.monomial N (encode (convert cs small))) a ≡ Actual.coefficient n cs a
  represents n cs small a = Interpretation.represents N n (convert cs small) a
    ∙ cong (λ ds → Actual.coefficient n ds a) (convert-values cs small)
