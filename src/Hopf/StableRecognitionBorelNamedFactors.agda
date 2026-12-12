{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelNamedFactors where

-- Countdown deletion retains the original actual factor name.
-- Each residual offset e at page k carries due(name) = k + e.
-- This makes subsequent tensor evaluation use the SAME original theta.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
open import Hopf.StableRecognitionBorelSubbasis using (All)
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrading as Grade
import Hopf.StableRecognitionBorelActualPool as Pool

module On (Index : Type) (due : Index → ℕ) where
  Entry : ℕ → ℕ → Type
  Entry k e = Σ[ a ∈ Index ] (due a ≡ k + e)

  Names : ℕ → Count.Pool → Type
  Names k es = All (Entry k) es

  next : (k : ℕ) (es : Count.Pool) → Names k es → Names (suc k) (Count.next es)
  next k [] names = tt
  next k (zero ∷ es) names = next k es (snd names)
  next k (suc e ∷ es) ((a , position) , names) =
    (a , position ∙ +-suc k e) , next k es names

  advance : (k : ℕ) (es : Count.Pool) → Names 0 es → Names k (Count.advance k es)
  advance zero es names = names
  advance (suc k) es names = next k (Count.advance k es) (advance k es names)

  active : (k e : ℕ) (entry : Entry k e) → k ≤ due (fst entry)
  active k e entry = subst (k ≤_) (sym (snd entry)) ≤SumLeft

  due-now : (k : ℕ) (entry : Entry k 0) → due (fst entry) ≡ k
  due-now k entry = snd entry ∙ +-zero k

  pending : (k e : ℕ) (entry : Entry k (suc e)) → k < due (fst entry)
  pending k e entry = subst (suc k ≤_) (sym (snd entry))
    (subst (suc k ≤_) (sym (+-suc k e)) ≤SumLeft)

private
  label-weight : (t e : ℕ) → Grade.At.weight t (Count.label t e) ≡ t + e
  label-weight t zero = sym (+-zero t)
  label-weight t (suc e) = refl

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module P = Pool.At m positive Q
  module Names = On P.Index P.offset

  initial-for : (n : ℕ) (name : Fin.Fin n → P.Index) → Names.Names 0 (P.B.pool-for n name)
  initial-for zero name = tt
  initial-for (suc n) name = (name (inl tt) , refl) , initial-for n (λ i → name (inr i))

  initial : Names.Names 0 P.B.pool
  initial = initial-for P.number P.B.name

  remaining : (k : ℕ) → Names.Names k (Count.advance k P.B.pool)
  remaining k = Names.advance k P.B.pool initial

  weight-agreement : (k e : ℕ) (entry : Names.Entry k e)
    → P.fiber-weight (fst entry) ≡ Grade.At.weight (suc k) (Count.label (suc k) e)
  weight-agreement k e entry = sym (P.offset-weight (fst entry))
    ∙ cong suc (snd entry) ∙ sym (label-weight (suc k) e)
