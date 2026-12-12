{-# OPTIONS --safe #-}
module Hopf.MilnorBoundedProfiles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; length)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as E
open import Hopf.StableRecognitionIndices using (Admissible; Adm; Weight)
open import Hopf.MilnorFiniteAdmissibles using (length-weight)
open import Hopf.MilnorPolynomialLinear using (list)
import Hopf.MilnorProfileAdmissibles as Profile
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorAdmissibleTargets

decodeVec : ∀ N → List ℕ → V.Vec ℕ N
decodeVec zero w = V.[]
decodeVec (suc N) [] = 0 V.∷ decodeVec N []
decodeVec (suc N) (a ∷ []) = a V.∷ decodeVec N []
decodeVec (suc N) (a ∷ b ∷ w) = (a ∸ (b + b)) V.∷ decodeVec N (b ∷ w)

decode-list : ∀ N w → list (decodeVec N w) ≡ Profile.decode N w
decode-list zero w = refl
decode-list (suc N) [] = cong (0 ∷_) (decode-list N [])
decode-list (suc N) (a ∷ []) = cong (a ∷_) (decode-list N [])
decode-list (suc N) (a ∷ b ∷ w) = cong ((a ∸ (b + b)) ∷_) (decode-list N (b ∷ w))

word-decode : ∀ N w → Admissible w → length w ≤ N → Profile.word (Profile.decode N w) ≡ w
word-decode zero [] adm small = refl
word-decode zero (a ∷ w) adm small = E.rec (¬-<-zero small)
word-decode (suc N) [] adm small = cong (Profile.extend 0) (word-decode N [] tt zero-≤)
word-decode (suc N) (zero ∷ []) adm small = E.rec (¬-<-zero adm)
word-decode (suc N) (suc a ∷ []) adm small = cong (Profile.extend (suc a)) (word-decode N [] tt zero-≤)
word-decode (suc N) (a ∷ b ∷ w) (large , adm) small =
  cong (Profile.extend (a ∸ (b + b))) (word-decode N (b ∷ w) adm (pred-≤-pred small))
  ∙ cong (_∷ b ∷ w) (≤-∸-+-cancel large)

module At (N n : ℕ) (small : n ≤ N) where
  module P = Polynomial.At N

  monomialOf : Adm n → V.Vec ℕ N
  monomialOf I = decodeVec N (I .fst)

  word-monomial : ∀ I → P.word (monomialOf I) ≡ I .fst
  word-monomial I = cong Profile.word (decode-list N (I .fst))
    ∙ word-decode N (I .fst) (I .snd .fst)
      (≤-trans (subst (length (I .fst) ≤_) (I .snd .snd) (length-weight (I .fst) (I .snd .fst))) small)

  degree-monomial : ∀ I → P.degree (monomialOf I) ≡ n
  degree-monomial I = cong Weight (word-monomial I) ∙ I .snd .snd

  profile-monomial : ∀ I → P.profile (monomialOf I) ≡ Hopf.MilnorAdmissibleTargets.targets (I .fst)
  profile-monomial I = sym (Profile.word-targets (list (monomialOf I)))
    ∙ cong Hopf.MilnorAdmissibleTargets.targets (word-monomial I)
