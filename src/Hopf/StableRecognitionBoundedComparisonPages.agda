{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBoundedComparisonPages where

-- A finite comparison family may depend on its actual page-bound
-- proof.  Transport a step AND its kernel links together when changing
-- that proof; then assemble the finite sequence with a specified end.
-- This is a conditional assembly lemma, not a source of PageSteps.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Ring
open import Cubical.Tactics.NatSolver
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonReverse as Reverse

module Over {ℓ : Level} (R : Ring ℓ) (D L : ℕ)
  (comparison : (s : ℕ) → s ≤ L → Grid.FiniteGrid.Comparison R) where
  private
    module G = Grid.FiniteGrid R
    module V = Reverse.Reverse R

  StepData : (s : ℕ) → s ≤ L → suc s ≤ L → Type ℓ
  StepData s start finish =
    Σ[ step ∈ G.PageStep D s (comparison s start) (comparison (suc s) finish) ]
      ((k : ℕ) (bound : suc k ≤ D) → V.AtBottom.KernelLinks step bound)

  module FromSteps
    (steps : (s : ℕ) (finish : suc s ≤ L)
      → StepData s (<-weaken finish) finish) where
    private
      at : (s : ℕ) (start : s ≤ L) (finish : suc s ≤ L)
        → StepData s start finish
      at s start finish = subst (λ proof → StepData s proof finish)
        (isProp≤ (<-weaken finish) start) (steps s finish)

      current-bound : (s n : ℕ) → suc s ≤ s + suc n
      current-bound s n = n , solveℕ!

      next-bound : (s n : ℕ) → s + suc n ≤ L → suc s ≤ L
      next-bound s n bound = ≤-trans (current-bound s n) bound

      tail-bound : (s n : ℕ) → s + suc n ≤ L → suc s + n ≤ L
      tail-bound s n bound = subst (_≤ L) (+-suc s n) bound

      comparison-path : (s t : ℕ) (a : s ≤ L) (b : t ≤ L)
        → s ≡ t → comparison s a ≡ comparison t b
      comparison-path s t a b path = cong
        (λ (z : Σ[ k ∈ ℕ ] k ≤ L) → comparison (fst z) (snd z))
        (Σ≡Prop (λ _ → isProp≤) path)

    pages : (s n : ℕ) (start : s ≤ L) → s + n ≤ L
      → G.Pages D s (comparison s start) n
    pages s zero start bound = G.done
    pages s (suc n) start bound = G.next
      (fst (at s start (next-bound s n bound)))
      (pages (suc s) n (next-bound s n bound) (tail-bound s n bound))

    terminal : (s n : ℕ) (start : s ≤ L) (bound : s + n ≤ L)
      → V.terminal (pages s n start bound) ≡ comparison (s + n) bound
    terminal s zero start bound =
      comparison-path s (s + zero) start bound (sym (+-zero s))
    terminal s (suc n) start bound =
      terminal (suc s) n (next-bound s n bound) (tail-bound s n bound)
      ∙ comparison-path (suc s + n) (s + suc n)
          (tail-bound s n bound) bound (sym (+-suc s n))

    coherent : (s n : ℕ) (start : s ≤ L) (bound : s + n ≤ L)
      (k : ℕ) (height : suc k ≤ D)
      → V.CoherentAtBottom k height (pages s n start bound)
    coherent s zero start bound k height = lift tt
    coherent s (suc n) start bound k height =
      snd (at s start (next-bound s n bound)) k height ,
      coherent (suc s) n (next-bound s n bound) (tail-bound s n bound) k height

    initial-pages : (n : ℕ) (bound : n ≤ L)
      → G.Pages D zero (comparison zero zero-≤) n
    initial-pages n bound = pages zero n zero-≤ bound

    initial-terminal : (n : ℕ) (bound : n ≤ L)
      → V.terminal (initial-pages n bound) ≡ comparison n bound
    initial-terminal n bound = terminal zero n zero-≤ bound

    initial-coherent : (n : ℕ) (bound : n ≤ L)
      (k : ℕ) (height : suc k ≤ D)
      → V.CoherentAtBottom k height (initial-pages n bound)
    initial-coherent n bound = coherent zero n zero-≤ bound
