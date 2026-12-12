{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelDyadic where

-- The squarefree choices now use exactly the original bounded
-- transgression index (s,I), not a redundant rectangular bit grid.
-- This is the finite fiber-basis interface for the Borel page model.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _·_; ·-identityˡ; ·-identityʳ; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.FinData as Digit
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.StableRecognitionIndices using (Gen; gdegree; Mon)
open import Hopf.StableRecognition using (K; classOf)
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionTransgressionGenerators as Generators
import Hopf.StableRecognitionBorelSquarefree as Squarefree
import Hopf.StableRecognitionBorelSupport as Support

private
  exponent≤power : (s : ℕ) → s ≤ pow2 s
  exponent≤power zero = zero-≤
  exponent≤power (suc s) = ≤-+-≤ (pow2-positive s) (exponent≤power s)

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  module F = Squarefree.At m positive Q
  module M = F.M
  module G = Generators.Successor m positive
  private
    module T = Total.On (K m)

    positive-weight : (x : M.Index) → 0 < gdegree (fst x)
    positive-weight x = <≤-trans positive ≤SumLeft

  module S = Support.On M.Index M.number M.enumeration Q (λ x → gdegree (fst x)) positive-weight

  Index : Type
  Index = G.BoundedIndex (suc Q)

  private
    generator-bound : (s : ℕ) (x : Gen m) → pow2 s · gdegree x ≤ Q → gdegree x ≤ Q
    generator-bound s x bound = ≤-trans
      (subst (_≤ pow2 s · gdegree x) (·-identityˡ (gdegree x))
        (≤-·ʳ {k = gdegree x} (pow2-positive s))) bound

    exponent-bound : (s : ℕ) (x : Gen m) → pow2 s · gdegree x ≤ Q → s ≤ Q
    exponent-bound s x bound = ≤-trans (exponent≤power s) (≤-trans
      (subst (_≤ pow2 s · gdegree x) (·-identityʳ (pow2 s))
        (≤-·ˡ {k = pow2 s} (<≤-trans positive ≤SumLeft))) bound)

    digit : Index → Digit.Fin (suc Q)
    digit ((s , x) , bound) = Digit.fromℕ' (suc Q) s
      (suc-≤-suc (exponent-bound s x (pred-≤-pred bound)))

    digit-value : (z : Index) → Digit.toℕ (digit z) ≡ fst (fst z)
    digit-value ((s , x) , bound) = Digit.toFromId' (suc Q) s
      (suc-≤-suc (exponent-bound s x (pred-≤-pred bound)))

  grid→index : S.Index → Index
  grid→index (((x , x-small) , j) , small) = (Digit.toℕ j , x) , suc-≤-suc small

  index→grid : Index → S.Index
  index→grid z@((s , x) , bound) =
    ((x , generator-bound s x (pred-≤-pred bound)) , digit z) ,
    subst (λ k → pow2 k · gdegree x ≤ Q) (sym (digit-value z)) (pred-≤-pred bound)

  grid-index-iso : Iso S.Index Index
  Iso.fun grid-index-iso = grid→index
  Iso.inv grid-index-iso = index→grid
  Iso.sec grid-index-iso z@((s , x) , bound) = Σ≡Prop (λ _ → isProp≤)
    (cong₂ _,_ (digit-value z) refl)
  Iso.ret grid-index-iso z@((x , j) , bound) = Σ≡Prop (λ _ → isProp≤)
    (cong₂ _,_ (Σ≡Prop (λ _ → isProp≤) refl)
      (Digit.inj-toℕ (digit-value (grid→index z))))

  Choices : Type
  Choices = Index → Bool

  to-grid : Choices → S.Choices
  to-grid c z = c (grid→index z)

  from-grid : S.Choices → Choices
  from-grid c z = c (index→grid z)

  to-from-grid : ∀ c → to-grid (from-grid c) ≡ c
  to-from-grid c = funExt λ z → cong c (Iso.ret grid-index-iso z)

  from-to-grid : ∀ c → from-grid (to-grid c) ≡ c
  from-to-grid c = funExt λ z → cong c (Iso.sec grid-index-iso z)

  degree : Choices → ℕ
  degree c = S.choice-degree (to-grid c)

  Homogeneous : ℕ → Type
  Homogeneous q = Σ[ c ∈ Choices ] (degree c ≡ q)

  choice-iso : (q : ℕ) → Iso (S.HomogeneousChoices q) (Homogeneous q)
  Iso.fun (choice-iso q) (c , grade) = from-grid c , cong S.choice-degree (to-from-grid c) ∙ grade
  Iso.inv (choice-iso q) (c , grade) = to-grid c , grade
  Iso.sec (choice-iso q) (c , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (from-to-grid c)
  Iso.ret (choice-iso q) (c , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (to-from-grid c)

  monomial-dyadic-iso : ∀ q → q ≤ Q → Iso (Mon m q) (Homogeneous q)
  monomial-dyadic-iso q range = compIso
    (compIso (F.monomial-squarefree-iso q range) (S.homogeneous-iso q range)) (choice-iso q)

  representative : ∀ {q} → Homogeneous q → Mon m q
  representative (c , grade) = F.representative (S.inflate (to-grid c) , grade)

  representative-is-inverse : ∀ q (range : q ≤ Q) (c : Homogeneous q)
    → representative c ≡ Iso.inv (monomial-dyadic-iso q range) c
  representative-is-inverse q range c = refl

  actual-product : ∀ {q} (c : Homogeneous q)
    → T.embed (classOf (representative c)) ≡ F.squarefree-value (S.inflate (to-grid (fst c)))
  actual-product (c , grade) = F.actual-squarefree-product (S.inflate (to-grid c) , grade)
