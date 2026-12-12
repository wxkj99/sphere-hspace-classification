{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSortedCounts where

-- Canonical sorted-list monomials.  Counts determine a sorted list;
-- insertion sorting preserves counts and every commutative fold.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ; injSuc; znots; snotz)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no; ¬_)

module On (X : Type) (key : X → ℕ)
  (key-injective : ∀ x y → key x ≡ key y → x ≡ y) where

  discrete : Discrete X
  discrete x y with discreteℕ (key x) (key y)
  ... | yes same = yes (key-injective x y same)
  ... | no different = no (λ same → different (cong key same))

  Before : X → List X → Type
  Before x [] = Unit
  Before x (y ∷ ys) = (key x ≤ key y) × Before x ys

  Sorted : List X → Type
  Sorted [] = Unit
  Sorted (x ∷ xs) = Before x xs × Sorted xs

  before-prop : ∀ x xs → isProp (Before x xs)
  before-prop x [] = isPropUnit
  before-prop x (y ∷ ys) = isProp× isProp≤ (before-prop x ys)

  sorted-prop : ∀ xs → isProp (Sorted xs)
  sorted-prop [] = isPropUnit
  sorted-prop (x ∷ xs) = isProp× (before-prop x xs) (sorted-prop xs)

  private
    before-trans : ∀ x y xs → key x ≤ key y → Before y xs → Before x xs
    before-trans x y [] xy lower = tt
    before-trans x y (z ∷ xs) xy lower = ≤-trans xy (fst lower) , before-trans x y xs xy (snd lower)

  insert : X → List X → List X
  insert x [] = x ∷ []
  insert x (y ∷ ys) with splitℕ-≤ (key x) (key y)
  ... | inl xy = x ∷ y ∷ ys
  ... | inr yx = y ∷ insert x ys

  private
    before-insert : ∀ a x xs → key a ≤ key x → Before a xs → Before a (insert x xs)
    before-insert a x [] ax lower = ax , tt
    before-insert a x (y ∷ ys) ax lower with splitℕ-≤ (key x) (key y)
    ... | inl xy = ax , lower
    ... | inr yx = fst lower , before-insert a x ys ax (snd lower)

  insert-sorted : ∀ x xs → Sorted xs → Sorted (insert x xs)
  insert-sorted x [] sorted = tt , tt
  insert-sorted x (y ∷ ys) sorted with splitℕ-≤ (key x) (key y)
  ... | inl xy = (xy , before-trans x y ys xy (fst sorted)) , sorted
  ... | inr yx = before-insert y x ys (<-weaken yx) (fst sorted) , insert-sorted x ys (snd sorted)

  sort : List X → List X
  sort [] = []
  sort (x ∷ xs) = insert x (sort xs)

  sort-sorted : ∀ xs → Sorted (sort xs)
  sort-sorted [] = tt
  sort-sorted (x ∷ xs) = insert-sorted x (sort xs) (sort-sorted xs)

  bump : X → X → ℕ → ℕ
  bump q x k with discrete q x
  ... | yes _ = suc k
  ... | no _ = k

  count : X → List X → ℕ
  count q [] = zero
  count q (x ∷ xs) = bump q x (count q xs)

  bump-injective : ∀ q x a b → bump q x a ≡ bump q x b → a ≡ b
  bump-injective q x a b same with discrete q x
  ... | yes _ = injSuc same
  ... | no _ = same

  bump-self : ∀ x k → bump x x k ≡ suc k
  bump-self x k with discrete x x
  ... | yes _ = refl
  ... | no different = Empty.rec (different refl)

  bump-other : ∀ q x k → ¬ (q ≡ x) → bump q x k ≡ k
  bump-other q x k different with discrete q x
  ... | yes same = Empty.rec (different same)
  ... | no _ = refl

  private
    bump-commute : ∀ q x y k → bump q x (bump q y k) ≡ bump q y (bump q x k)
    bump-commute q x y k with discrete q x | discrete q y
    ... | yes _ | yes _ = refl
    ... | yes _ | no _ = refl
    ... | no _ | yes _ = refl
    ... | no _ | no _ = refl

  count-insert : ∀ q x xs → count q (insert x xs) ≡ bump q x (count q xs)
  count-insert q x [] = refl
  count-insert q x (y ∷ ys) with splitℕ-≤ (key x) (key y)
  ... | inl xy = refl
  ... | inr yx = cong (bump q y) (count-insert q x ys) ∙ bump-commute q y x (count q ys)

  count-sort : ∀ q xs → count q (sort xs) ≡ count q xs
  count-sort q [] = refl
  count-sort q (x ∷ xs) = count-insert q x (sort xs) ∙ cong (bump q x) (count-sort q xs)

  private
    zero-before : ∀ q y xs → key q < key y → Before y xs → count q xs ≡ zero
    zero-before q y [] qy lower = refl
    zero-before q y (x ∷ xs) qy lower =
      bump-other q x (count q xs)
        (λ same → <-irrefl (subst (_< key x) (cong key same) (<≤-trans qy (fst lower))))
      ∙ zero-before q y xs qy (snd lower)

    strict-head-zero : ∀ q y ys → key q < key y → Sorted (y ∷ ys) → count q (y ∷ ys) ≡ zero
    strict-head-zero q y ys qy sorted =
      bump-other q y (count q ys) (λ same → <-irrefl (subst (_< key y) (cong key same) qy))
      ∙ zero-before q y ys qy (fst sorted)

    tail-counts : ∀ x y xs ys → x ≡ y
      → (∀ q → count q (x ∷ xs) ≡ count q (y ∷ ys))
      → (∀ q → count q xs ≡ count q ys)
    tail-counts x y xs ys same counts q = bump-injective q x _ _
      (counts q ∙ cong (λ y → count q (y ∷ ys)) (sym same))

  counts-injective : ∀ xs ys → Sorted xs → Sorted ys
    → (∀ q → count q xs ≡ count q ys) → xs ≡ ys
  counts-injective [] [] sx sy counts = refl
  counts-injective [] (y ∷ ys) sx sy counts = Empty.rec (znots (counts y ∙ bump-self y (count y ys)))
  counts-injective (x ∷ xs) [] sx sy counts = Empty.rec (snotz (sym (bump-self x (count x xs)) ∙ counts x))
  counts-injective (x ∷ xs) (y ∷ ys) sx sy counts with key x ≟ key y
  ... | lt xy = Empty.rec (snotz (sym (bump-self x (count x xs)) ∙ counts x ∙ strict-head-zero x y ys xy sy))
  ... | gt yx = Empty.rec (snotz (sym (bump-self y (count y ys)) ∙ sym (counts y) ∙ strict-head-zero y x xs yx sx))
  ... | eq same = cong₂ _∷_ same-head
    (counts-injective xs ys (snd sx) (snd sy) (tail-counts x y xs ys same-head counts))
    where same-head = key-injective x y same

  sort-identity : ∀ xs → Sorted xs → sort xs ≡ xs
  sort-identity xs sorted = counts-injective (sort xs) xs (sort-sorted xs) sorted (λ q → count-sort q xs)

  -- The fold theorem applies both to natural-number weighted sums and
  -- to the actual total cohomology ring, so sorting preserves degree
  -- and cup-product value in the same construction.
  module Fold {Y : Type} (unit : Y) (_*_ : Y → Y → Y)
    (assoc : ∀ a b c → (a * b) * c ≡ a * (b * c))
    (comm : ∀ a b → a * b ≡ b * a)
    (value : X → Y) where

    fold : List X → Y
    fold [] = unit
    fold (x ∷ xs) = value x * fold xs

    fold-insert : ∀ x xs → fold (insert x xs) ≡ value x * fold xs
    fold-insert x [] = refl
    fold-insert x (y ∷ ys) with splitℕ-≤ (key x) (key y)
    ... | inl xy = refl
    ... | inr yx = cong (value y *_) (fold-insert x ys)
      ∙ sym (assoc (value y) (value x) (fold ys))
      ∙ cong (_* fold ys) (comm (value y) (value x))
      ∙ assoc (value x) (value y) (fold ys)

    fold-sort : ∀ xs → fold (sort xs) ≡ fold xs
    fold-sort [] = refl
    fold-sort (x ∷ xs) = fold-insert x (sort xs) ∙ cong (value x *_) (fold-sort xs)
