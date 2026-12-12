{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.LowRankSquares where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Bool using (Bool; true; false; true≢false)
open import Cubical.Data.Nat using (ℕ; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_; yes)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
import Hopf.AdemPresentation as A
open import Hopf.StableRecognitionIndices
open import Hopf.StableRecognition using (q; F₂)
open import Hopf.StableRecognitionDetection using (module Detection)
open import Hopf.StableRecognitionSeparation using (module Reduction)
open import Hopf.StableRecognitionCoefficientSearch using (rows-from-nonzero)
open import Hopf.StableRecognitionNonzeroRows using (nonzero-rows)
open import Hopf.GeometricAdem using (from-master)
open import Hopf.GeometricAdemMaster using (master)
open import Hopf.MilnorFiniteBoolean using (module Coordinates)

module At (n : ℕ) (positive : 0 < n) (small : n < 3) where
  private
    letter : Adm n
    letter = (n ∷ []) , positive , +-zero n

    -- Two leading letters have weight at least 2 + 1.
    word : (x : Adm n) → x .fst ≡ n ∷ []
    word ([] , _ , p) = Empty.rec (¬-<-zero (subst (0 <_) (sym p) positive))
    word ((i ∷ []) , _ , p) = cong (_∷ []) (sym (+-zero i) ∙ p)
    word ((i ∷ j ∷ w) , ad , p) = Empty.rec (<-irrefl (≤-trans small (subst (3 ≤_) p bound)))
      where
      pos = head-positive j w (ad .snd)
      bound : 3 ≤ Weight (i ∷ j ∷ w)
      bound = ≤-+-≤ (≤-trans (≤-+-≤ pos pos) (ad .fst)) (≤-trans pos ≤SumLeft)

    unique : (x : Adm n) → x ≡ letter
    unique x = Σ≡Prop (λ w → isProp× (admissibleProp w) (isSetℕ _ _)) (word x)

    -- Every index equals letter, so its coordinate test is constant true:
    -- the sole coefficient is just the parity of the list of summands.
    module C = Coordinates (Adm n) (λ x y → yes (unique x ∙ sym (unique y)))
    basis : F₂ (Adm n) ≃ A.Op n
    basis = q , Detection.admissible-basis (from-master master) n n
      (Reduction.separates n n (rows-from-nonzero n n (nonzero-rows n n ≤-refl)))

    single : F₂ (Adm n)
    single = Q.[ letter ∷ [] ]
    generator : q single ≡ A.Sq n
    generator = cong (A._+A A.zeroOp) (Q.eq/ _ _ (A.unitR (A.sq n)))
      ∙ Q.eq/ _ _ (A.aComm (A.sq n) A.nul) ∙ Q.eq/ _ _ (A.aUnit (A.sq n))

  opaque
    nonzero : ¬ (A.Sq n ≡ A.zeroOp)
    nonzero p = true≢false (cong (λ v → C.coefficient v letter)
      (isoFunInjective (equivToIso basis) single Q.[ [] ] (generator ∙ p)))

    scalar : (a : A.Op n) → (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq n)
    scalar a = choose (C.coefficient v letter) refl
      where
      v : F₂ (Adm n)
      v = invEq basis a
      choose : (b : Bool) → C.coefficient v letter ≡ b → (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq n)
      choose false p = inl (sym (secEq basis a) ∙ cong q (C.separates v Q.[ [] ] (λ _ → p)))
      choose true p = inr (sym (secEq basis a) ∙ cong q (C.separates v single (λ _ → p)) ∙ generator)

module One = At 1 ≤-refl (1 , refl)
module Two = At 2 zero-<suc ≤-refl
