{-# OPTIONS --safe #-}
module Hopf.BoundedKunnethGraded where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; isSetBool)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Data.FinData.Properties using (discreteFin; isSetFin)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BoundedKunnethBasis using (Bits)
import Hopf.BoundedKunnethGradedSum as Sums

module At (levels count : ℕ) (size : Fin levels → ℕ)
  (index : Fin count ≃ (Σ[ s ∈ Fin levels ] Fin (size s))) (s₀ : Fin levels) where
  Index = Σ[ s ∈ Fin levels ] Fin (size s)
  level : Fin count → Fin levels
  level i = index .fst i .fst
  Sparse : Type
  Sparse = Σ[ v ∈ Bits count ] ((i : Fin count) → ¬ (level i ≡ s₀) → v i ≡ false)

  embed : Fin (size s₀) → Fin count
  embed k = invEq index (s₀ , k)
  restrict : Sparse → Bits (size s₀)
  restrict v k = fst v (embed k)

  private
    packedAt : Bits (size s₀) → (p : Index) → Dec (fst p ≡ s₀) → Bool
    packedAt b (s , k) (no _) = false
    packedAt b (s , k) (yes p) = b (subst (λ s → Fin (size s)) p k)
    packed : Bits (size s₀) → Index → Bool
    packed b (s , k) = packedAt b (s , k) (discreteFin s s₀)

    packed-off : ∀ b p → ¬ (fst p ≡ s₀) → packed b p ≡ false
    packed-off b (s , k) bad with discreteFin s s₀
    ... | yes p = Empty.rec (bad p)
    ... | no _ = refl
    packed-on : ∀ b k → packed b (s₀ , k) ≡ b k
    packed-on b k with discreteFin s₀ s₀
    ... | no bad = Empty.rec (bad refl)
    ... | yes p = cong b (cong (λ q → subst (λ s → Fin (size s)) q k) (isSetFin s₀ s₀ p refl)
      ∙ substRefl {B = λ s → Fin (size s)} k)

    move : (p : Index) (path : fst p ≡ s₀)
      → p ≡ (s₀ , subst (λ s → Fin (size s)) path (snd p))
    move (s , k) path i = path i , subst-filler (λ s → Fin (size s)) path k i

  extend : Bits (size s₀) → Sparse
  extend b = (λ i → packed b (index .fst i)) , λ i → packed-off b (index .fst i)

  private
    extend-restrict : (v : Sparse) → extend (restrict v) ≡ v
    extend-restrict v = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetBool _ _) (funExt point)
      where
      point : ∀ i → packed (restrict v) (index .fst i) ≡ fst v i
      point i = choose (discreteFin (level i) s₀)
        where
        choose : (test : Dec (level i ≡ s₀))
          → packedAt (restrict v) (index .fst i) test ≡ fst v i
        choose (no bad) = sym (snd v i bad)
        choose (yes path) = cong (λ p → fst v (invEq index p)) (sym (move (index .fst i) path))
          ∙ cong (fst v) (retEq index i)

    restrict-extend : ∀ b → restrict (extend b) ≡ b
    restrict-extend b = funExt λ k → cong (packed b) (secEq index (s₀ , k)) ∙ packed-on b k

  equivalence : Sparse ≃ Bits (size s₀)
  equivalence = isoToEquiv (iso restrict extend restrict-extend extend-restrict)

  embed-injective : ∀ k l → embed k ≡ embed l → k ≡ l
  embed-injective k l path = subst
    (λ p → PathP (λ i → Fin (size (p i))) k l)
    (isSetFin s₀ s₀ (cong fst pair-path) refl) (λ i → pair-path i .snd)
    where
    pair-path : Path Index (s₀ , k) (s₀ , l)
    pair-path = sym (secEq index (s₀ , k)) ∙ cong (index .fst) path ∙ secEq index (s₀ , l)

  module Sum (V : Space) (rows : (s : Fin levels) → Fin (size s) → Space.C V) where
    open Space V using (C; z)
    module S = Sums.At V
    module L = S.L
    row : Fin count → C
    row i = rows (level i) (index .fst i .snd)

    private
      supported : (v : Sparse) (i : Fin count)
        → (Σ[ k ∈ Fin (size s₀) ] (embed k ≡ i)) ⊎ (S.scalar (fst v i) (row i) ≡ z)
      supported v i = choose (discreteFin (level i) s₀)
        where
        choose : Dec (level i ≡ s₀)
          → (Σ[ k ∈ Fin (size s₀) ] (embed k ≡ i)) ⊎ (S.scalar (fst v i) (row i) ≡ z)
        choose (no bad) = inr (cong (λ b → S.scalar b (row i)) (snd v i bad))
        choose (yes path) = inl (subst (λ s → Fin (size s)) path (index .fst i .snd) ,
          cong (invEq index) (sym (move (index .fst i) path)) ∙ retEq index i)

      row-embed : ∀ k → row (embed k) ≡ rows s₀ k
      row-embed k = cong (λ p → rows (fst p) (snd p)) (secEq index (s₀ , k))

    formula : (v : Sparse) → L.sum count row (fst v)
      ≡ L.sum (size s₀) (rows s₀) (restrict v)
    formula v = S.sum-fold count row (fst v)
      ∙ S.Embedding.supported count (size s₀) embed embed-injective
        (λ i → S.scalar (fst v i) (row i)) (supported v)
      ∙ cong (S.fold (size s₀)) (funExt λ k → cong (S.scalar (restrict v k)) (row-embed k))
      ∙ sym (S.sum-fold (size s₀) (rows s₀) (restrict v))
