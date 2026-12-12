{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelFiniteRestriction where

-- Finite restriction of a natural-number sum, with no chosen ordering
-- compatibility.  The proof counts the same explicit finite dependent
-- sum in two ways.  Values outside the decidable subset are exactly zero.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.FinSet.Base using (isFinOrd→isFinSet; isPropIsFinSet)
import Cubical.Data.SumFin as Fin
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty

finite-cardinality : {X : Type} {n m : ℕ} → X ≃ Fin.Fin n → X ≃ Fin.Fin m → n ≡ m
finite-cardinality left right = cong fst
  (isPropIsFinSet (isFinOrd→isFinSet (_ , left)) (isFinOrd→isFinSet (_ , right)))

sum-enumeration : {X : Type} (N : ℕ) (enumeration : X ≃ Fin.Fin N) (value : X → ℕ)
  → (Σ[ x ∈ X ] Fin.Fin (value x)) ≃ Fin.Fin (Fin.totalSum (λ i → value (invEq enumeration i)))
sum-enumeration N enumeration value = compEquiv
  (Σ-cong-equiv enumeration (λ x → pathToEquiv (cong Fin.Fin (cong value (sym (retEq enumeration x))))))
  (Fin.SumFinΣ≃ N (λ i → value (invEq enumeration i)))

module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N)
  (P : X → Type) (prop : ∀ x → isProp (P x)) (decide : ∀ x → Dec (P x))
  (M : ℕ) (sub-enumeration : Σ X P ≃ Fin.Fin M) where

  extend : (Σ X P → ℕ) → X → ℕ
  extend f x with decide x
  ... | yes p = f (x , p)
  ... | no _ = 0

  private
    fiber-equivalence : (f : Σ X P → ℕ) (x : X)
      → Fin.Fin (extend f x) ≃ (Σ[ p ∈ P x ] Fin.Fin (f (x , p)))
    fiber-equivalence f x with decide x
    ... | yes p = invEquiv (Σ-contractFst (p , prop x p))
    ... | no bad = Empty.uninhabEquiv Empty.rec (λ z → bad (fst z))

    restriction : (f : Σ X P → ℕ)
      → (Σ[ x ∈ X ] Fin.Fin (extend f x)) ≃ (Σ[ z ∈ Σ X P ] Fin.Fin (f z))
    restriction f = compEquiv (Σ-cong-equiv-snd (fiber-equivalence f)) (invEquiv Σ-assoc-≃)

  sum-restriction : (f : Σ X P → ℕ)
    → Fin.totalSum (λ i → extend f (invEq enumeration i))
      ≡ Fin.totalSum (λ i → f (invEq sub-enumeration i))
  sum-restriction f = finite-cardinality
    (sum-enumeration N enumeration (extend f))
    (compEquiv (restriction f) (sum-enumeration M sub-enumeration f))

module Rectangular (X Y : Type) (N M L : ℕ)
  (left : X ≃ Fin.Fin N) (right : Y ≃ Fin.Fin M)
  (rectangle : X × Y ≃ Fin.Fin L) where

  sum-rectangle : (f : X × Y → ℕ)
    → Fin.totalSum (λ i → Fin.totalSum (λ j → f (invEq left i , invEq right j)))
      ≡ Fin.totalSum (λ k → f (invEq rectangle k))
  sum-rectangle f = finite-cardinality
    (compEquiv (Σ-cong-equiv-snd (λ x → sum-enumeration M right (λ y → f (x , y))))
      (sum-enumeration N left (λ x → Fin.totalSum (λ j → f (x , invEq right j)))))
    (compEquiv (invEquiv Σ-assoc-≃) (sum-enumeration L rectangle f))
