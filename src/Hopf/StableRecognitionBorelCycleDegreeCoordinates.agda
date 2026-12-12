{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelCycleDegreeCoordinates where

-- Move an actual retained cycle through its two bidegree equalities.
-- Both its underlying value and its specified next-page quotient move
-- through the SAME equalities, including the finite-bound witness.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

private
  dependent-map : {I : Type} (C V : I → Type) (f : (i : I) → C i → V i)
    {i j : I} (p : i ≡ j) (x : C i)
    → f j (subst C p x) ≡ subst V p (f i x)
  dependent-map C V f {i} p = J (λ j p → (x : C i)
      → f j (subst C p x) ≡ subst V p (f i x))
    (λ x → cong (f i) (substRefl {B = C} x) ∙ sym (substRefl {B = V} (f i x))) p

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R

  module At (cap s : ℕ) (Current Next : G.Grid)
    (differential : (p q : ℕ) → p + q ≤ cap → G.Differential s Current p q)
    (coordinate : (p q : ℕ) (bound : p + q ≤ cap)
      → LinearIso (Homology.H-module (G.Differential.window (differential p q bound))) (Next p q)) where
    private
      Index : Type
      Index = Σ[ degree ∈ ℕ × ℕ ] (fst degree + snd degree ≤ cap)

      window : Index → Window {R = R}
      window ((p , q) , bound) = G.Differential.window (differential p q bound)

      cycles : Index → Type
      cycles i = Homology.Cycles.H₁ (window i)

      current next : Index → Type
      current ((p , q) , bound) = fst (Current p q)
      next ((p , q) , bound) = fst (Next p q)

      after : (i : Index) → cycles i → next i
      after ((p , q) , bound) z = fst (LinearIso.forward (coordinate p q bound))
        (Homology.cycle-class (window ((p , q) , bound)) z)

      index-path : {p q r u : ℕ} (bound : p + q ≤ cap) (bound' : r + u ≤ cap)
        → p ≡ r → q ≡ u → Path Index ((p , q) , bound) ((r , u) , bound')
      index-path bound bound' a b = ΣPathP ((λ i → a i , b i) , isProp→PathP (λ _ → isProp≤) _ _)

    move : {p q r u : ℕ} (bound : p + q ≤ cap) (bound' : r + u ≤ cap)
      → p ≡ r → q ≡ u
      → Homology.Cycles.H₁ (G.Differential.window (differential p q bound))
      → Homology.Cycles.H₁ (G.Differential.window (differential r u bound'))
    move bound bound' a b = subst cycles (index-path bound bound' a b)

    current-value : {p q r u : ℕ} (bound : p + q ≤ cap) (bound' : r + u ≤ cap)
      (a : p ≡ r) (b : q ≡ u)
      (z : Homology.Cycles.H₁ (G.Differential.window (differential p q bound)))
      → fst (move bound bound' a b z) ≡ subst2 (λ p q → fst (Current p q)) a b (fst z)
    current-value bound bound' a b z = dependent-map cycles current (λ i → fst)
      (index-path bound bound' a b) z

    next-value : {p q r u : ℕ} (bound : p + q ≤ cap) (bound' : r + u ≤ cap)
      (a : p ≡ r) (b : q ≡ u)
      (z : Homology.Cycles.H₁ (G.Differential.window (differential p q bound)))
      → fst (LinearIso.forward (coordinate r u bound'))
          (Homology.cycle-class (G.Differential.window (differential r u bound')) (move bound bound' a b z))
        ≡ subst2 (λ p q → fst (Next p q)) a b
          (fst (LinearIso.forward (coordinate p q bound))
            (Homology.cycle-class (G.Differential.window (differential p q bound)) z))
    next-value bound bound' a b z = dependent-map cycles next after (index-path bound bound' a b) z

    retained : {p q r u : ℕ} (bound : p + q ≤ cap) (bound' : r + u ≤ cap)
      (a : p ≡ r) (b : q ≡ u)
      (z : Homology.Cycles.H₁ (G.Differential.window (differential p q bound)))
      (v : fst (Next p q))
      → v ≡ fst (LinearIso.forward (coordinate p q bound))
          (Homology.cycle-class (G.Differential.window (differential p q bound)) z)
      → subst2 (λ p q → fst (Next p q)) a b v
        ≡ fst (LinearIso.forward (coordinate r u bound'))
          (Homology.cycle-class (G.Differential.window (differential r u bound')) (move bound bound' a b z))
    retained bound bound' a b z v equality =
      cong (subst2 (λ p q → fst (Next p q)) a b) equality ∙ sym (next-value bound bound' a b z)
