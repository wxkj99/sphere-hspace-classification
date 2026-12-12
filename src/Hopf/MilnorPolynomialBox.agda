{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialBox where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; and-identityʳ; and-zeroʳ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.Properties using (FinVec≃Vec)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Data.FinData.Properties using (inj-toℕ; fromℕ'; toFromId'; toℕ<n)
open import Cubical.Data.SumFin using (FinData≃SumFin)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΠ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.MilnorFiniteBoolean as Boolean
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients

-- A finite box has an actual enumeration.  No finite-support assertion
-- is inferred from the type of an arbitrary coefficient function.
Small : ∀ {N} → ℕ → V.Vec ℕ N → Type
Small b V.[] = Unit
Small b (x V.∷ xs) = (x < b) × Small b xs

small? : ∀ {N} b (v : V.Vec ℕ N) → Dec (Small b v)
small? b V.[] = yes tt
small? b (x V.∷ xs) with <Dec x b | small? b xs
... | no bad | _ = no (λ p → bad (fst p))
... | yes low | no bad = no (λ p → bad (snd p))
... | yes low | yes rest = yes (low , rest)

small-monotone : ∀ {N b c} (v : V.Vec ℕ N) → b ≤ c → Small b v → Small c v
small-monotone V.[] le h = tt
small-monotone (x V.∷ xs) le (low , rest) = ≤-trans low le , small-monotone xs le rest

size : ∀ {N} → V.Vec ℕ N → ℕ
size V.[] = 0
size (x V.∷ xs) = suc x + size xs

size-bound : ∀ {N} (v : V.Vec ℕ N) → Small (size v) v
size-bound V.[] = tt
size-bound (x V.∷ xs) = ≤SumLeft , small-monotone xs ≤SumRight (size-bound xs)

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N

  Outside : ℕ → (Mon → Bool) → Type
  Outside b f = ∀ v → ¬ Small b v → f v ≡ false

  module Box (b : ℕ) where
    Index = V.Vec (Fin b) N
    ord : isFinOrd Index
    ord = EquivPresIsFinOrd (FinVec≃Vec N)
      (isFinOrdΠ (Fin N) (N , FinData≃SumFin) (λ _ → Fin b) (λ _ → b , FinData≃SumFin))

    embed : Index → Mon
    embed = V.map toℕ

    private
      inject : ∀ {n} (x y : V.Vec (Fin b) n) → V.map toℕ x ≡ V.map toℕ y → x ≡ y
      inject V.[] V.[] p = refl
      inject (x V.∷ xs) (y V.∷ ys) p = cong₂ V._∷_
        (inj-toℕ (cong V.head p)) (inject xs ys (cong V.tail p))

      contained : ∀ {n} (x : V.Vec (Fin b) n) → Small b (V.map toℕ x)
      contained V.[] = tt
      contained (x V.∷ xs) = toℕ<n x , contained xs

      inverse : ∀ {n} (v : V.Vec ℕ n) → Small b v → V.Vec (Fin b) n
      inverse V.[] h = V.[]
      inverse (x V.∷ xs) (low , rest) = fromℕ' b x low V.∷ inverse xs rest

      inverse-law : ∀ {n} (v : V.Vec ℕ n) (h : Small b v) → V.map toℕ (inverse v h) ≡ v
      inverse-law V.[] h = refl
      inverse-law (x V.∷ xs) (low , rest) = cong₂ V._∷_
        (toFromId' b x low) (inverse-law xs rest)

      n : ℕ
      n = fst ord
      e = snd ord

    polynomial : (Mon → Bool) → P
    polynomial f = realize Q.[ Boolean.select n (λ i → f (embed (invEq e i))) (λ i → embed (invEq e i)) ]

    private
      expansion : ∀ f v → C.coefficient (polynomial f) v
        ≡ Boolean.sumFin n (λ i → f (embed (invEq e i)) and C.B.delta (embed (invEq e i)) v)
      expansion f v = C.coefficient-realize
        Q.[ Boolean.select n (λ i → f (embed (invEq e i))) (λ i → embed (invEq e i)) ] v
        ∙ Boolean.sum-select (λ w → C.B.delta w v) n
          (λ i → f (embed (invEq e i))) (λ i → embed (invEq e i))

      within : ∀ f v → Small b v → C.coefficient (polynomial f) v ≡ f v
      within f v h = expansion f v ∙ Boolean.sumFin-only n
        (λ i → f (embed (invEq e i)) and C.B.delta (embed (invEq e i)) v)
        (fst e (inverse v h)) (f v)
        (cong₂ _and_ (cong f hit) (C.B.delta-same _ _ hit) ∙ and-identityʳ (f v))
        (λ i apart → cong (f (embed (invEq e i)) and_)
          (C.B.delta-apart _ _ (λ same → apart
            (sym (secEq e i) ∙ cong (fst e)
              (inject (invEq e i) (inverse v h) (same ∙ sym (inverse-law v h))))))
          ∙ and-zeroʳ (f (embed (invEq e i))))
        where
        hit : embed (invEq e (fst e (inverse v h))) ≡ v
        hit = cong embed (retEq e (inverse v h)) ∙ inverse-law v h

      beyond : ∀ f v → ¬ Small b v → C.coefficient (polynomial f) v ≡ false
      beyond f v outside = expansion f v ∙ Boolean.sumFin-zero n
        (λ i → f (embed (invEq e i)) and C.B.delta (embed (invEq e i)) v)
        (λ i → cong (f (embed (invEq e i)) and_)
          (C.B.delta-apart _ _ (λ same → outside (subst (Small b) same (contained (invEq e i)))))
          ∙ and-zeroʳ (f (embed (invEq e i))))

    opaque
      realizes : ∀ f → Outside b f → ∀ v → C.coefficient (polynomial f) v ≡ f v
      realizes f finite v with small? b v
      ... | yes h = within f v h
      ... | no outside = beyond f v outside ∙ sym (finite v outside)

  private
    list-bound : List Mon → ℕ
    list-bound [] = 0
    list-bound (v ∷ vs) = size v + list-bound vs

    list-finite : ∀ vs → Outside (list-bound vs) (C.coefficient (sumPoly vs))
    list-finite [] v outside = refl
    list-finite (x ∷ xs) v outside = cong₂ _⊕_
      (C.B.delta-apart x v (λ same → outside
        (subst (Small (size x + list-bound xs)) same
          (small-monotone x ≤SumLeft (size-bound x)))))
      (list-finite xs v (λ small → outside (small-monotone v ≤SumRight small)))

  opaque
    finite : ∀ p → PT.∥ Σ[ b ∈ ℕ ] Outside b (C.coefficient p) ∥₁
    finite p = PT.map (λ { (xs , same) → list-bound xs ,
      (λ v outside → sym (cong (λ q → C.coefficient q v) same) ∙ list-finite xs v outside) }) (span p)

  -- The constructed polynomial is unique, by the actual DS coefficient
  -- separation theorem, and recovers every finitely supported input.
  realize-bounded : (b : ℕ) (f : Mon → Bool) → Outside b f
    → Σ[ p ∈ P ] ((v : Mon) → C.coefficient p v ≡ f v)
  realize-bounded b f finite = Box.polynomial b f , Box.realizes b f finite
