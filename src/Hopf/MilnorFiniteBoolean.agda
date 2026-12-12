{-# OPTIONS --safe #-}
module Hopf.MilnorFiniteBoolean where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq; invEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; znots; injSuc)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; true≢false; isSetBool; ⊕-identityʳ; and-identityʳ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd; isFinSet→Discrete)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΠ)
open import Cubical.Data.SumFin using (SumFin2≃Bool)
import Cubical.Data.SumFin as F
open import Cubical.Relation.Nullary using (Discrete; yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂)
import Hopf.StableRecognitionParity as P
open import Hopf.MilnorTriangularLists using (sum; fold; fold-add)

sumFin : ∀ n → (F.Fin n → Bool) → Bool
sumFin zero f = false
sumFin (suc n) f = f F.fzero ⊕ sumFin n (λ i → f (F.fsuc i))

sumFin-zero : ∀ n f → (∀ i → f i ≡ false) → sumFin n f ≡ false
sumFin-zero zero f gone = refl
sumFin-zero (suc n) f gone = cong₂ _⊕_ (gone F.fzero)
  (sumFin-zero n (λ i → f (F.fsuc i)) (λ i → gone (F.fsuc i)))

sumFin-only : ∀ n f (i : F.Fin n) b → f i ≡ b
  → (∀ j → ¬ (j ≡ i) → f j ≡ false) → sumFin n f ≡ b
sumFin-only (suc n) f F.fzero b hit miss = cong₂ _⊕_ hit
  (sumFin-zero n (λ j → f (F.fsuc j)) (λ j → miss (F.fsuc j)
    (λ p → znots (sym (cong (F.toℕ {suc n}) p))))) ∙ ⊕-identityʳ b
sumFin-only (suc n) f (F.fsuc i) b hit miss = cong₂ _⊕_
  (miss F.fzero (λ p → znots (cong (F.toℕ {suc n}) p)))
  (sumFin-only n (λ j → f (F.fsuc j)) i b hit
    (λ j apart → miss (F.fsuc j) (λ p → apart (F.toℕ-injective (injSuc (cong (F.toℕ {suc n}) p))))))

select : ∀ {X : Type} n → (F.Fin n → Bool) → (F.Fin n → X) → List X
select zero f e = []
select (suc n) f e with f F.fzero
... | false = select n (λ i → f (F.fsuc i)) (λ i → e (F.fsuc i))
... | true = e F.fzero ∷ select n (λ i → f (F.fsuc i)) (λ i → e (F.fsuc i))

sum-select : ∀ {X : Type} (k : X → Bool) n f e
  → sum k (select n f e) ≡ sumFin n (λ i → f i and k (e i))
sum-select k zero f e = refl
sum-select k (suc n) f e with f F.fzero
... | false = sum-select k n (λ i → f (F.fsuc i)) (λ i → e (F.fsuc i))
... | true = cong (k (e F.fzero) ⊕_) (sum-select k n (λ i → f (F.fsuc i)) (λ i → e (F.fsuc i)))

module Coordinates (X : Type) (discrete : Discrete X) where
  module F₂X = P.Free X
  module N = F₂X.Normalize discrete

  delta : X → X → Bool
  delta x y with discrete x y
  ... | yes _ = true
  ... | no _ = false

  delta-same : ∀ x y → x ≡ y → delta x y ≡ true
  delta-same x y same with discrete x y
  ... | yes _ = refl
  ... | no apart = E.rec (apart same)

  delta-apart : ∀ x y → ¬ (x ≡ y) → delta x y ≡ false
  delta-apart x y apart with discrete x y
  ... | yes same = E.rec (apart same)
  ... | no _ = refl

  coefficient : F₂ X → X → Bool
  coefficient v x = fold (λ y → delta y x) v

  private
    rest-zero : ∀ x xs → N.Fresh x xs → sum (λ y → delta y x) xs ≡ false
    rest-zero x [] fresh = refl
    rest-zero x (y ∷ ys) fresh = cong₂ _⊕_
      (delta-apart y x (λ p → fresh .fst (sym p))) (rest-zero x ys (fresh .snd))
    double : ∀ b → b ⊕ b ≡ false
    double false = refl
    double true = refl

  opaque
    zero-kernel : ∀ v → (∀ x → coefficient v x ≡ false) → v ≡ F₂X.zeroF
    zero-kernel = Q.elimProp (λ _ → isPropΠ (λ _ → Q.squash/ _ _)) onList
      where
      onList : ∀ xs → (∀ x → coefficient Q.[ xs ] x ≡ false) → Q.[ xs ] ≡ F₂X.zeroF
      onList xs gone = finish (N.normal xs) (N.normal-nodup xs) (N.normal-equal xs)
        where
        finish : ∀ (ys : List X) → N.NoDup ys → Path (F₂ X) Q.[ ys ] Q.[ xs ] → Q.[ xs ] ≡ F₂X.zeroF
        finish [] nd same = sym same
        finish (y ∷ ys) (fresh , nd) same = E.rec (true≢false
          (sym (cong₂ _⊕_ (delta-same y y refl) (rest-zero y ys fresh))
            ∙ cong (λ v → coefficient v y) same ∙ gone y))

    separates : ∀ v w → (∀ x → coefficient v x ≡ coefficient w x) → v ≡ w
    separates v w same = F₂X.sum-zero v w (zero-kernel (v F₂X.⊕F w) λ x →
      fold-add (λ y → delta y x) v w ∙ cong (_⊕ coefficient w x) (same x) ∙ double (coefficient w x))

  module Finite (ord : isFinOrd X) where
    private
      n = ord .fst
      e = ord .snd

    vector : (X → Bool) → F₂ X
    vector f = Q.[ select n (λ i → f (invEq e i)) (invEq e) ]

    opaque
      coefficient-vector : ∀ f x → coefficient (vector f) x ≡ f x
      coefficient-vector f x = sum-select (λ y → delta y x) n (λ i → f (invEq e i)) (invEq e)
        ∙ sumFin-only n (λ i → f (invEq e i) and delta (invEq e i) x) (e .fst x) (f x)
          (cong₂ _and_ (cong f (retEq e x)) (delta-same (invEq e (e .fst x)) x (retEq e x))
            ∙ and-identityʳ (f x))
          (λ i apart → cong (f (invEq e i) and_) (delta-apart (invEq e i) x
            (λ p → apart (sym (secEq e i) ∙ cong (e .fst) p))) ∙ gone (f (invEq e i)))
        where
        gone : ∀ b → b and false ≡ false
        gone false = refl
        gone true = refl

    coordinateIso : Iso (F₂ X) (X → Bool)
    Iso.fun coordinateIso = coefficient
    Iso.inv coordinateIso = vector
    Iso.sec coordinateIso f = funExt (coefficient-vector f)
    Iso.ret coordinateIso v = separates (vector (coefficient v)) v (coefficient-vector (coefficient v))

    finite : isFinOrd (F₂ X)
    finite = EquivPresIsFinOrd (invEquiv (isoToEquiv coordinateIso))
      (isFinOrdΠ X ord (λ _ → Bool) (λ _ → 2 , invEquiv SumFin2≃Bool))
