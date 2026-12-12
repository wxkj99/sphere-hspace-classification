{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelTermPropagation where

-- A term built from specified retained atoms has a specified ACTUAL
-- cycle representative.  Its next value is the evaluation of the same
-- ordered term in the next-page products.  No associativity or ring
-- presentation is required, and every product stays in the finite cap.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Cubical.Tactics.NatSolver
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionHomologyPairing
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelTerms as Terms
import Hopf.StableRecognitionBorelTermEvaluation as Evaluation
import Hopf.StableRecognitionBorelRetainedProducts as Retained

private
  shuffle-total : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle-total a b c d = solveℕ!

left-total : (a b c d : ℕ) → a + c ≤ (a + b) + (c + d)
left-total a b c d = subst (a + c ≤_) (sym (shuffle-total a b c d)) ≤SumLeft

right-total : (a b c d : ℕ) → b + d ≤ (a + b) + (c + d)
right-total a b c d = subst (b + d ≤_) (sym (shuffle-total a b c d)) ≤SumRight

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R
    module Tree = Retained.Over R

  record Leaf (W : Window {R = R}) (N : LeftModule R ℓ-zero)
    (coordinate : LinearIso (Homology.H-module W) N)
    (now : fst (Window.center W)) (later : fst N) : Type where
    field
      cycle : Homology.Cycles.H₁ W
      current : fst cycle ≡ now
      next : later ≡ fst (LinearIso.forward coordinate) (Homology.cycle-class W cycle)

  module At (Index : Type) (weight : Index → ℕ) (cap s : ℕ)
    (Current Next : G.Grid)
    (differential : (p q : ℕ) → p + q ≤ cap → G.Differential s Current p q)
    (coordinate : (p q : ℕ) (bound : p + q ≤ cap)
      → LinearIso (Homology.H-module (G.Differential.window (differential p q bound))) (Next p q))
    (unit : fst (Current 0 0)) (unit-next : fst (Next 0 0))
    (x : (a : Index) → fst (Current 0 (weight a)))
    (x-next : (a : Index) → fst (Next 0 (weight a)))
    (y : (a : Index) → fst (Current (suc (weight a)) 0))
    (y-next : (a : Index) → fst (Next (suc (weight a)) 0))
    (product : (p q r u : ℕ) → (p + r) + (q + u) ≤ cap
      → Bilinear (Current p q) (Current r u) (Current (p + r) (q + u)))
    (product-next : (p q r u : ℕ) → (p + r) + (q + u) ≤ cap
      → Bilinear (Next p q) (Next r u) (Next (p + r) (q + u))) where

    module T = Terms.On Index weight

    window : (p q : ℕ) → p + q ≤ cap → Window {R = R}
    window p q bound = G.Differential.window (differential p q bound)

    left-bound : (p q r u : ℕ) → (p + r) + (q + u) ≤ cap → p + q ≤ cap
    left-bound p q r u total = ≤-trans (left-total p r q u) total

    right-bound : (p q r u : ℕ) → (p + r) + (q + u) ≤ cap → r + u ≤ cap
    right-bound p q r u total = ≤-trans (right-total p r q u) total

    module Now = Evaluation.On Index weight (λ p q → fst (Current p q)) cap unit x y
      (λ p q r u total → Bilinear.value (product p q r u total))
    module Later = Evaluation.On Index weight (λ p q → fst (Next p q)) cap unit-next x-next y-next
      (λ p q r u total → Bilinear.value (product-next p q r u total))

    module WithPairing
      (pairing : (p q r u : ℕ) (total : (p + r) + (q + u) ≤ cap)
        → CyclePairing (window p q (left-bound p q r u total))
          (window r u (right-bound p q r u total)) (window (p + r) (q + u) total))
      (current-product : (p q r u : ℕ) (total : (p + r) + (q + u) ≤ cap)
        (a : Homology.Cycles.H₁ (window p q (left-bound p q r u total)))
        (b : Homology.Cycles.H₁ (window r u (right-bound p q r u total)))
        → fst (Bilinear.value (CyclePairing.cycles (pairing p q r u total)) a b)
          ≡ Bilinear.value (product p q r u total) (fst a) (fst b))
      (next-product : (p q r u : ℕ) (total : (p + r) + (q + u) ≤ cap)
        (a : Homology.H (window p q (left-bound p q r u total)))
        (b : Homology.H (window r u (right-bound p q r u total)))
        → Bilinear.value (product-next p q r u total)
            (fst (LinearIso.forward (coordinate p q (left-bound p q r u total))) a)
            (fst (LinearIso.forward (coordinate r u (right-bound p q r u total))) b)
          ≡ fst (LinearIso.forward (coordinate (p + r) (q + u) total))
            (Induced.product (pairing p q r u total) a b)) where

      module WithLeaves (Allowed : Index → Type)
        (unit-leaf : (bound : 0 ≤ cap)
          → Leaf (window 0 0 bound) (Next 0 0) (coordinate 0 0 bound) unit unit-next)
        (x-leaf : (a : Index) → Allowed a → (bound : weight a ≤ cap)
          → Leaf (window 0 (weight a) bound) (Next 0 (weight a))
            (coordinate 0 (weight a) bound) (x a) (x-next a))
        (y-leaf : (a : Index) → Allowed a → (bound : suc (weight a) + 0 ≤ cap)
          → Leaf (window (suc (weight a)) 0 bound) (Next (suc (weight a)) 0)
            (coordinate (suc (weight a)) 0 bound) (y a) (y-next a)) where

        Supported : T.Term → Type
        Supported T.one = Unit
        Supported (T.X due a) = Allowed a
        Supported (T.Y a) = Allowed a
        Supported (u T.⊗ v) = Supported u × Supported v

        private
          atom : {p q : ℕ} {bound : p + q ≤ cap}
            {now : fst (Current p q)} {later : fst (Next p q)}
            → Leaf (window p q bound) (Next p q) (coordinate p q bound) now later
            → Tree.ProductTree (window p q bound) (Next p q) (coordinate p q bound)
          atom {later = later} leaf = Tree.atom (Leaf.cycle leaf) later (Leaf.next leaf)

        tree : (t : T.Term) → Supported t → (bound : T.p t + T.q t ≤ cap)
          → Tree.ProductTree (window (T.p t) (T.q t) bound)
            (Next (T.p t) (T.q t)) (coordinate (T.p t) (T.q t) bound)
        tree T.one active bound = atom (unit-leaf bound)
        tree (T.X due a) active bound = atom (x-leaf a active bound)
        tree (T.Y a) active bound = atom (y-leaf a active bound)
        tree (u T.⊗ v) active bound = Tree.multiply
          (pairing (T.p u) (T.q u) (T.p v) (T.q v) bound)
          (product-next (T.p u) (T.q u) (T.p v) (T.q v) bound)
          (next-product (T.p u) (T.q u) (T.p v) (T.q v) bound)
          (tree u (fst active) (left-bound (T.p u) (T.q u) (T.p v) (T.q v) bound))
          (tree v (snd active) (right-bound (T.p u) (T.q u) (T.p v) (T.q v) bound))

        cycle : (t : T.Term) → Supported t → (bound : T.p t + T.q t ≤ cap)
          → Homology.Cycles.H₁ (window (T.p t) (T.q t) bound)
        cycle t active bound = Tree.cycle (tree t active bound)

        current-value : (t : T.Term) (active : Supported t) (bound : T.p t + T.q t ≤ cap)
          → fst (cycle t active bound) ≡ Now.evaluate t bound
        current-value T.one active bound = Leaf.current (unit-leaf bound)
        current-value (T.X due a) active bound = Leaf.current (x-leaf a active bound)
        current-value (T.Y a) active bound = Leaf.current (y-leaf a active bound)
        current-value (u T.⊗ v) active bound = current-product
            (T.p u) (T.q u) (T.p v) (T.q v) bound _ _
          ∙ cong₂ (Bilinear.value (product (T.p u) (T.q u) (T.p v) (T.q v) bound))
            (current-value u (fst active) _ ∙ cong (Now.evaluate u) (isProp≤ _ _))
            (current-value v (snd active) _ ∙ cong (Now.evaluate v) (isProp≤ _ _))

        next-value : (t : T.Term) (active : Supported t) (bound : T.p t + T.q t ≤ cap)
          → Tree.next-value (tree t active bound) ≡ Later.evaluate t bound
        next-value T.one active bound = refl
        next-value (T.X due a) active bound = refl
        next-value (T.Y a) active bound = refl
        next-value (u T.⊗ v) active bound =
          cong₂ (Bilinear.value (product-next (T.p u) (T.q u) (T.p v) (T.q v) bound))
            (next-value u (fst active) _ ∙ cong (Later.evaluate u) (isProp≤ _ _))
            (next-value v (snd active) _ ∙ cong (Later.evaluate v) (isProp≤ _ _))

        propagate : (t : T.Term) (active : Supported t) (bound : T.p t + T.q t ≤ cap)
          → Later.evaluate t bound
            ≡ fst (LinearIso.forward (coordinate (T.p t) (T.q t) bound))
              (Homology.cycle-class (window (T.p t) (T.q t) bound) (cycle t active bound))
        propagate t active bound = sym (next-value t active bound) ∙ Tree.propagate (tree t active bound)
