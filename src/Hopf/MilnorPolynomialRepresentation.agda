{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialRepresentation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Bool using (false; _⊕_; isSetBool)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Hopf.RelationDual using (Dual)
open Dual
open import Hopf.StableRecognitionSums using (F₂; relabel)
open import Hopf.StableRecognitionIndices using (Adm)
open import Hopf.MilnorTriangularLists using (fold; fold-relabel)
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorBoundedProfiles as Bounded
import Hopf.MilnorActualDual as ActualDual
import Hopf.StableRecognitionActualCoefficients as Actual

module At (N : ℕ) where
  open Polynomial.At N

  Pure : ℕ → List Mon → Type
  Pure n [] = Unit
  Pure n (x ∷ xs) = (degree x ≡ n) × Pure n xs

  Homogeneous : ℕ → P → Type
  Homogeneous n p = PT.∥ Σ[ xs ∈ List Mon ] (Pure n xs × (sumPoly xs ≡ p)) ∥₁

  homogeneous-zero : ∀ n → Homogeneous n z
  homogeneous-zero n = PT.∣ [] , tt , refl ∣₁

  pure-append : ∀ n xs ys → Pure n xs → Pure n ys → Pure n (xs ++ ys)
  pure-append n [] ys hx hy = hy
  pure-append n (x ∷ xs) ys (d , hx) hy = d , pure-append n xs ys hx hy

  homogeneous-add : ∀ n p q → Homogeneous n p → Homogeneous n q → Homogeneous n (p ⊞ q)
  homogeneous-add n p q = PT.map2 λ { (xs , hx , px) (ys , hy , py) →
    (xs ++ ys) , pure-append n xs ys hx hy , sum-append xs ys ∙ cong₂ _⊞_ px py }

  opaque
    homogeneous-wrong : ∀ n m p → Homogeneous m p → ¬ (n ≡ m) → ∀ a → evaluate n p a ≡ false
    homogeneous-wrong n m p homogeneous apart a = PT.rec (isSetBool _ _) finish homogeneous
      where
      onList : ∀ xs → Pure m xs → evaluate n (sumPoly xs) a ≡ false
      onList [] pure = refl
      onList (x ∷ xs) (degree , pure) = cong₂ _⊕_
        (wrong-degree n x (λ same → apart (same ∙ degree)) a) (onList xs pure)
      finish : (Σ[ xs ∈ List Mon ] (Pure m xs × (sumPoly xs ≡ p))) → evaluate n p a ≡ false
      finish (xs , pure , same) = cong (λ q → evaluate n q a) (sym same) ∙ onList xs pure

  module Represent (n : ℕ) (small : n ≤ N) where
    module B = Bounded.At N n small
    module A = ActualDual.At n

    polynomial : Dual n → P
    polynomial f = realize (relabel B.monomialOf (A.coordinates f))

    private
      pure-map : ∀ (xs : List (Adm n)) → Pure n (map B.monomialOf xs)
      pure-map [] = tt
      pure-map (x ∷ xs) = B.degree-monomial x , pure-map xs

      homogeneous-vector : ∀ v → Homogeneous n (realize (relabel B.monomialOf v))
      homogeneous-vector = Q.elimProp (λ _ → PT.squash₁) λ xs → PT.∣ map B.monomialOf xs , pure-map xs , refl ∣₁

    homogeneous : ∀ f → Homogeneous n (polynomial f)
    homogeneous f = homogeneous-vector (A.coordinates f)

    opaque
      represents : ∀ f a → evaluate n (polynomial f) a ≡ eval f a
      represents f a = eval-realize n (relabel B.monomialOf (A.coordinates f)) a
        ∙ fold-relabel (λ x → Actual.coefficient n (profile x) a) B.monomialOf (A.coordinates f)
        ∙ cong (λ h → fold h (A.coordinates f)) (funExt λ I → cong (λ cs → Actual.coefficient n cs a) (B.profile-monomial I))
        ∙ A.represents f a
