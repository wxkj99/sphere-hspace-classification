{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelDifferentialDegreeCoordinates where

-- The real down map commutes with the two displayed degree paths and
-- the bound proof.  The same coordinate moves its input and output.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

private
  dependent-map : {I : Type} (A B : I → Type) (f : (i : I) → A i → B i)
    {i j : I} (p : i ≡ j) (x : A i)
    → f j (subst A p x) ≡ subst B p (f i x)
  dependent-map A B f {i} p = J (λ j p → (x : A i)
      → f j (subst A p x) ≡ subst B p (f i x))
    (λ x → cong (f i) (substRefl {B = A} x) ∙ sym (substRefl {B = B} (f i x))) p

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R

  module At (cap s : ℕ) (E : G.Grid)
    (differential : (p q : ℕ) → p + q ≤ cap → G.Differential s E p q) where
    private
      Index = Σ (ℕ × ℕ) (λ d → fst d + snd d ≤ cap)
      A B : Index → Type
      A ((p , q) , bound) = fst (E p q)
      B ((p , q) , bound) = fst (G.outgoing s E p q)
      down : (i : Index) → A i → B i
      down ((p , q) , bound) = fst (G.Differential.down (differential p q bound))

    value : (p q r u : ℕ) (old : p + q ≤ cap) (new : r + u ≤ cap)
      (pp : p ≡ r) (qq : q ≡ u) (x : fst (E p q))
      → fst (G.Differential.down (differential r u new))
          (subst2 (λ p q → fst (E p q)) pp qq x)
        ≡ subst2 (λ p q → fst (G.outgoing s E p q)) pp qq
          (fst (G.Differential.down (differential p q old)) x)
    value p q r u old new pp qq x = dependent-map A B down path x
      where
      path : Path Index ((p , q) , old) ((r , u) , new)
      path = ΣPathP ((λ i → pp i , qq i) , isProp→PathP (λ _ → isProp≤) old new)
