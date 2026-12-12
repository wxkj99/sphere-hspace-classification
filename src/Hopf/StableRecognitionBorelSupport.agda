{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelSupport where

-- Replace the rectangular bit array by choices on exactly the dyadic
-- indices of weight <= Q.  Extension by false and restriction are
-- inverse on every homogeneous component of degree <= Q.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _·_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Vec.Base using (lookup)
open import Cubical.Data.Vec.Properties using (FinVec→Vec; FinVec→Vec→FinVec; Vec→FinVec→Vec)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2)
import Hopf.StableRecognitionBorelBinaryFamily as Binary

module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N)
  (Q : ℕ) (weight : X → ℕ) (positive : ∀ x → 0 < weight x) where
  module B = Binary.On X N enumeration Q weight positive

  Index : Type
  Index = Σ[ z ∈ X × Digit.Fin (suc Q) ] (pow2 (Digit.toℕ (snd z)) · weight (fst z) ≤ Q)

  Choices : Type
  Choices = Index → Bool

  restrict : B.Bits → Choices
  restrict bs ((x , j) , bound) = lookup j (bs x)

  extend-entry : Choices → (x : X) → Digit.Fin (suc Q) → Bool
  extend-entry c x j with ≤Dec (pow2 (Digit.toℕ j) · weight x) Q
  ... | yes bound = c ((x , j) , bound)
  ... | no _ = false

  inflate : Choices → B.Bits
  inflate c x = FinVec→Vec (extend-entry c x)

  inflate-lookup : ∀ c x j → lookup j (inflate c x) ≡ extend-entry c x j
  inflate-lookup c x j = funExt⁻ (FinVec→Vec→FinVec (extend-entry c x)) j

  private
    entry-present : ∀ c x j bound → extend-entry c x j ≡ c ((x , j) , bound)
    entry-present c x j bound with ≤Dec (pow2 (Digit.toℕ j) · weight x) Q
    ... | yes actual = cong c (Σ≡Prop (λ _ → isProp≤) refl)
    ... | no bad = Empty.rec (bad bound)

    entry-restrict : (bs : B.Bits) → B.bit-degree bs ≤ Q → ∀ x j
      → extend-entry (restrict bs) x j ≡ lookup j (bs x)
    entry-restrict bs small x j with ≤Dec (pow2 (Digit.toℕ j) · weight x) Q
    ... | yes bound = refl
    ... | no outside = sym (B.outside-zero bs small x j outside)

  restrict-inflate : (c : Choices) → restrict (inflate c) ≡ c
  restrict-inflate c = funExt λ { ((x , j) , bound) →
    inflate-lookup c x j ∙ entry-present c x j bound }

  inflate-restrict : (bs : B.Bits) → B.bit-degree bs ≤ Q → inflate (restrict bs) ≡ bs
  inflate-restrict bs small = funExt λ x →
    sym (Vec→FinVec→Vec (inflate (restrict bs) x))
    ∙ cong FinVec→Vec (funExt λ j → inflate-lookup (restrict bs) x j ∙ entry-restrict bs small x j)
    ∙ Vec→FinVec→Vec (bs x)

  choice-degree : Choices → ℕ
  choice-degree c = B.bit-degree (inflate c)

  HomogeneousChoices : ℕ → Type
  HomogeneousChoices q = Σ[ c ∈ Choices ] (choice-degree c ≡ q)

  homogeneous-iso : ∀ q → q ≤ Q → Iso (B.HomogeneousBits q) (HomogeneousChoices q)
  Iso.fun (homogeneous-iso q range) (bs , grade) = restrict bs ,
    cong B.bit-degree (inflate-restrict bs (subst (_≤ Q) (sym grade) range)) ∙ grade
  Iso.inv (homogeneous-iso q range) (c , grade) = inflate c , grade
  Iso.sec (homogeneous-iso q range) (c , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (restrict-inflate c)
  Iso.ret (homogeneous-iso q range) (bs , grade) = Σ≡Prop (λ _ → isSetℕ _ _)
    (inflate-restrict bs (subst (_≤ Q) (sym grade) range))
