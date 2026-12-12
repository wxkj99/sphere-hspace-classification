{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialLinear where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; inj-+m)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; isSetBool; ⊕-assoc; ⊕-comm; ⊕-identityʳ; and-zeroʳ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.AbGroup using (AbGroupStr)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly; PolyCommRing)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Relation.Nullary using (¬_)
open import Hopf.AdemPresentation using (Op)
open import Hopf.RelationDual using (Dual)
open Dual
open import Hopf.StableRecognitionIndices using (Weight; Adm; evalAdm)
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under)
open import Hopf.MilnorTriangularLists using (sum; fold)
open import Hopf.MilnorDualCoordinates using (equal-on-admissibles)
open import Hopf.MilnorDyadicDegrees using (powerSum; targets-degree; coefficient-off-degree)
import Hopf.MilnorProfileAdmissibles as Profile
import Hopf.StableRecognitionActualCoefficients as Actual
import Hopf.MilnorPolynomialCore as Core

list : ∀ {N} → V.Vec ℕ N → List ℕ
list V.[] = []
list (x V.∷ xs) = x ∷ list xs

private
  bit : fst ℤ/2CommRing → Bool
  bit = ℤ/2-elim false true
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  open CommRingStr (snd ℤ/2CommRing) using () renaming (0r to c0; 1r to c1; _+_ to _+c_)
  bit-add : ∀ a b → bit (a +c b) ≡ bit a ⊕ bit b
  bit-add = ℤ/2-elim (ℤ/2-elim refl refl) (ℤ/2-elim refl refl)
  scalar-add : ∀ a b x → (bit a and x) ⊕ (bit b and x) ≡ bit (a +c b) and x
  scalar-add = ℤ/2-elim (ℤ/2-elim (λ x → refl) (λ x → refl))
    (ℤ/2-elim (λ x → ⊕-identityʳ x) (λ { false → refl ; true → refl }))
  and-add : ∀ a b c → a and (b ⊕ c) ≡ (a and b) ⊕ (a and c)
  and-add false b c = refl
  and-add true b c = refl
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = sym (⊕-assoc a b (c ⊕ d)) ∙ cong (a ⊕_)
    (⊕-assoc b c d ∙ cong (_⊕ d) (⊕-comm b c) ∙ sym (⊕-assoc c b d)) ∙ ⊕-assoc a c (b ⊕ d)

module At (N : ℕ) where
  open Core.At N public

  profile : Mon → List ℕ
  profile xs = Profile.profile (list xs)
  word : Mon → List ℕ
  word xs = Profile.word (list xs)
  degree : Mon → ℕ
  degree xs = Weight (word xs)
  index : ∀ xs → Adm (degree xs)
  index xs = word xs , Profile.word-admissible (list xs) , refl

  profile-degree : ∀ xs → degree xs + length (profile xs) ≡ powerSum (profile xs)
  profile-degree xs = subst (λ cs → degree xs + length cs ≡ powerSum cs)
    (Profile.word-targets (list xs)) (targets-degree (word xs) (Profile.word-admissible (list xs)))

  evaluate : ∀ n → P → Op n → Bool
  evaluate n p a = DS.DS-Rec-Set.f Mon (λ _ → C) (λ _ → str) Bool isSetBool false
    (λ xs c → bit c and Actual.coefficient n (profile xs) a) _⊕_ ⊕-assoc ⊕-identityʳ ⊕-comm
    (λ _ → refl) (λ xs c d → scalar-add c d (Actual.coefficient n (profile xs) a)) p

  eval-base : ∀ n xs a → evaluate n (monomial xs) a ≡ Actual.coefficient n (profile xs) a
  eval-base n xs a = refl

  opaque
    eval-linear : ∀ n p a b → evaluate n p (a Hopf.AdemPresentation.+A b) ≡ evaluate n p a ⊕ evaluate n p b
    eval-linear n = DS.DS-Ind-Prop.f Mon (λ _ → C) (λ _ → str)
      (λ p → ∀ a b → evaluate n p (a Hopf.AdemPresentation.+A b) ≡ evaluate n p a ⊕ evaluate n p b)
      (λ _ → isPropΠ2 λ _ _ → isSetBool _ _) (λ _ _ → refl)
      (λ xs c a b → cong (bit c and_) (Actual.coefficient-add n (profile xs) a b)
        ∙ and-add (bit c) (Actual.coefficient n (profile xs) a) (Actual.coefficient n (profile xs) b))
      (λ {p} {q} hp hq a b → cong₂ _⊕_ (hp a b) (hq a b)
        ∙ shuffle (evaluate n p a) (evaluate n p b) (evaluate n q a) (evaluate n q b))

  interpretation : ∀ n → P → Dual n
  eval (interpretation n p) = evaluate n p
  additivity (interpretation n p) = eval-linear n p

  zeroDual : ∀ n → Dual n
  eval (zeroDual n) _ = false
  additivity (zeroDual n) _ _ = refl

  opaque
    wrong-degree : ∀ n xs → ¬ (n ≡ degree xs) → ∀ a → evaluate n (monomial xs) a ≡ false
    wrong-degree n xs apart = equal-on-admissibles (interpretation n (monomial xs)) (zeroDual n) λ I →
      Actual.on-admissible n (profile xs) I ∙ coefficient-off-degree (I .fst) (profile xs)
        (λ p → apart (sym (I .snd .snd) ∙ inj-+m (p ∙ sym (profile-degree xs))))

  opaque
    eval-list : ∀ n xs a → evaluate n (sumPoly xs) a ≡ sum (λ x → Actual.coefficient n (profile x) a) xs
    eval-list n [] a = refl
    eval-list n (x ∷ xs) a = cong (Actual.coefficient n (profile x) a ⊕_) (eval-list n xs a)

    eval-realize : ∀ n v a → evaluate n (realize v) a ≡ fold (λ x → Actual.coefficient n (profile x) a) v
    eval-realize n v a = Q.elimProp
      (λ v → isSetBool (evaluate n (realize v) a) (fold (λ x → Actual.coefficient n (profile x) a) v))
      (λ xs → eval-list n xs a) v
