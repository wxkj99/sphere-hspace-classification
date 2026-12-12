{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteExponents where

-- For an explicitly finite ordered generator type, exponent functions
-- are equivalent to sorted monomials.  Weighted degree is preserved.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-zero; +-assoc; +-comm; isSetℕ; injSuc; znots; snotz)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Hopf.StableRecognitionSortedCounts as Sorting

module On (X : Type) (key : X → ℕ)
  (key-injective : ∀ x y → key x ≡ key y → x ≡ y)
  (N : ℕ) (enumeration : X ≃ Fin.Fin N) where

  module S = Sorting.On X key key-injective

  repeat : X → ℕ → List X
  repeat x zero = []
  repeat x (suc k) = x ∷ repeat x k

  expand : (k : ℕ) → (Fin.Fin k → X) → (Fin.Fin k → ℕ) → List X
  expand zero name exponent = []
  expand (suc k) name exponent = repeat (name (inl tt)) (exponent (inl tt))
    ++ expand k (λ i → name (inr i)) (λ i → exponent (inr i))

  private
    bump-plus : ∀ q x a b → S.bump q x (a + b) ≡ S.bump q x a + b
    bump-plus q x a b with S.discrete q x
    ... | yes _ = refl
    ... | no _ = refl

  count-append : ∀ q xs ys → S.count q (xs ++ ys) ≡ S.count q xs + S.count q ys
  count-append q [] ys = refl
  count-append q (x ∷ xs) ys = cong (S.bump q x) (count-append q xs ys)
    ∙ bump-plus q x (S.count q xs) (S.count q ys)

  count-repeat-self : ∀ x k → S.count x (repeat x k) ≡ k
  count-repeat-self x zero = refl
  count-repeat-self x (suc k) = S.bump-self x (S.count x (repeat x k)) ∙ cong suc (count-repeat-self x k)

  count-repeat-other : ∀ q x k → ¬ (q ≡ x) → S.count q (repeat x k) ≡ zero
  count-repeat-other q x zero different = refl
  count-repeat-other q x (suc k) different = S.bump-other q x (S.count q (repeat x k)) different
    ∙ count-repeat-other q x k different

  private
    expand-absent : ∀ k (name : Fin.Fin k → X) exponent q
      → (∀ i → ¬ (q ≡ name i)) → S.count q (expand k name exponent) ≡ zero
    expand-absent zero name exponent q absent = refl
    expand-absent (suc k) name exponent q absent = count-append q _ _
      ∙ cong₂ _+_ (count-repeat-other q (name (inl tt)) (exponent (inl tt)) (absent (inl tt)))
        (expand-absent k (λ i → name (inr i)) (λ i → exponent (inr i)) q (λ i → absent (inr i)))

  count-expand : ∀ k (name : Fin.Fin k → X)
    → (∀ i j → name i ≡ name j → i ≡ j)
    → (exponent : Fin.Fin k → ℕ) → (i : Fin.Fin k)
    → S.count (name i) (expand k name exponent) ≡ exponent i
  count-expand zero name inject exponent ()
  count-expand (suc k) name inject exponent (inl tt) = count-append (name (inl tt)) _ _
    ∙ cong₂ _+_ (count-repeat-self (name (inl tt)) (exponent (inl tt)))
      (expand-absent k (λ i → name (inr i)) (λ i → exponent (inr i)) (name (inl tt))
        (λ i same → znots (cong Fin.toℕ (inject (inl tt) (inr i) same))))
    ∙ +-zero (exponent (inl tt))
  count-expand (suc k) name inject exponent (inr i) = count-append (name (inr i)) _ _
    ∙ cong₂ _+_ (count-repeat-other (name (inr i)) (name (inl tt)) (exponent (inl tt))
        (λ same → snotz (cong Fin.toℕ (inject (inr i) (inl tt) same))))
      (count-expand k (λ i → name (inr i))
        (λ i j same → Fin.toℕ-injective (injSuc (cong Fin.toℕ (inject (inr i) (inr j) same))))
        (λ i → exponent (inr i)) i)

  Monomial : Type
  Monomial = Σ[ xs ∈ List X ] S.Sorted xs

  Exponents : Type
  Exponents = X → ℕ

  counts : Monomial → Exponents
  counts m x = S.count x (fst m)

  expanded : Exponents → List X
  expanded f = expand N (invEq enumeration) (λ i → f (invEq enumeration i))

  normalize : Exponents → Monomial
  normalize f = S.sort (expanded f) , S.sort-sorted (expanded f)

  private
    name-injective : ∀ i j → invEq enumeration i ≡ invEq enumeration j → i ≡ j
    name-injective i j same = sym (secEq enumeration i) ∙ cong (fst enumeration) same ∙ secEq enumeration j

  counts-normalize : (f : Exponents) → counts (normalize f) ≡ f
  counts-normalize f = funExt λ x → S.count-sort x (expanded f)
    ∙ cong (λ q → S.count q (expanded f)) (sym (retEq enumeration x))
    ∙ count-expand N (invEq enumeration) name-injective
      (λ i → f (invEq enumeration i)) (fst enumeration x)
    ∙ cong f (retEq enumeration x)

  normalize-counts : (m : Monomial) → normalize (counts m) ≡ m
  normalize-counts m = Σ≡Prop S.sorted-prop
    (S.counts-injective _ (fst m) (snd (normalize (counts m))) (snd m)
      (funExt⁻ (counts-normalize (counts m))))

  exponent-iso : Iso Monomial Exponents
  Iso.fun exponent-iso = counts
  Iso.inv exponent-iso = normalize
  Iso.sec exponent-iso = counts-normalize
  Iso.ret exponent-iso = normalize-counts

  module Weighted (weight : X → ℕ) where
    private
      module F = S.Fold zero _+_ (λ a b c → sym (+-assoc a b c)) +-comm weight

    degree : List X → ℕ
    degree = F.fold

    exponent-degree : Exponents → ℕ
    exponent-degree f = Fin.totalSum (λ i → f (invEq enumeration i) · weight (invEq enumeration i))

    private
      degree-append : ∀ xs ys → degree (xs ++ ys) ≡ degree xs + degree ys
      degree-append [] ys = refl
      degree-append (x ∷ xs) ys = cong (weight x +_) (degree-append xs ys)
        ∙ +-assoc (weight x) (degree xs) (degree ys)

      degree-repeat : ∀ x k → degree (repeat x k) ≡ k · weight x
      degree-repeat x zero = refl
      degree-repeat x (suc k) = cong (weight x +_) (degree-repeat x k)

      degree-expand : ∀ k (name : Fin.Fin k → X) exponent
        → degree (expand k name exponent) ≡ Fin.totalSum (λ i → exponent i · weight (name i))
      degree-expand zero name exponent = refl
      degree-expand (suc k) name exponent = degree-append _ _
        ∙ cong₂ _+_ (degree-repeat (name (inl tt)) (exponent (inl tt)))
          (degree-expand k (λ i → name (inr i)) (λ i → exponent (inr i)))

    degree-normalize : ∀ f → degree (fst (normalize f)) ≡ exponent-degree f
    degree-normalize f = F.fold-sort (expanded f)
      ∙ degree-expand N (invEq enumeration) (λ i → f (invEq enumeration i))

    degree-counts : ∀ m → degree (fst m) ≡ exponent-degree (counts m)
    degree-counts m = sym (cong (λ m → degree (fst m)) (normalize-counts m)) ∙ degree-normalize (counts m)

    HomogeneousMonomial : ℕ → Type
    HomogeneousMonomial d = Σ[ m ∈ Monomial ] (degree (fst m) ≡ d)

    HomogeneousExponents : ℕ → Type
    HomogeneousExponents d = Σ[ f ∈ Exponents ] (exponent-degree f ≡ d)

    homogeneous-iso : ∀ d → Iso (HomogeneousMonomial d) (HomogeneousExponents d)
    Iso.fun (homogeneous-iso d) (m , deg) = counts m , sym (degree-counts m) ∙ deg
    Iso.inv (homogeneous-iso d) (f , deg) = normalize f , degree-normalize f ∙ deg
    Iso.sec (homogeneous-iso d) (f , deg) = Σ≡Prop (λ _ → isSetℕ _ _) (counts-normalize f)
    Iso.ret (homogeneous-iso d) (m , deg) = Σ≡Prop (λ _ → isSetℕ _ _) (normalize-counts m)
