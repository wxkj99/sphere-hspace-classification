{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelTermInitialPure where

-- Structural induction for the original ordered evaluator.  Its
-- product input is only the ordinary pure-insertion square, which the
-- actual finite geometric multiplication supplies.  No associativity,
-- arbitrary cohomology spanning, or exterior relation is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionBorelTermCohomology as Classes
import Hopf.StableRecognitionBorelTermEvaluation as Evaluate
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

module On (Index : Type) (weight : Index → ℕ) (B F : Type)
  (x-class : (a : Index) → Cohomology.coHom (weight a) ℤ/2 F)
  (y-class : (a : Index) → Cohomology.coHom (suc (weight a)) ℤ/2 B) where
  private
    module C = Classes.On Index weight B F x-class y-class
    module T = C.T
    module I = Insertion.On B F

  module WithEvaluation (A : ℕ → ℕ → Type) (cap : ℕ)
    (unit : A 0 0) (x : (a : Index) → A 0 (weight a))
    (y : (a : Index) → A (suc (weight a)) 0)
    (product : (p q s r : ℕ) → (p + s) + (q + r) ≤ cap
      → A p q → A s r → A (p + s) (q + r))
    (ordinary : (p q : ℕ) → p + q ≤ cap → A p q
      → Cohomology.coHom p (Cohomology.coHomGr q ℤ/2 F) B)
    (unit-value : (bound : 0 ≤ cap) → ordinary 0 0 bound unit ≡ C.inserted T.one)
    (x-value : (due : Bool) (a : Index) (bound : weight a ≤ cap)
      → ordinary 0 (weight a) bound (x a) ≡ C.inserted (T.X due a))
    (y-value : (a : Index) (bound : suc (weight a) + 0 ≤ cap)
      → ordinary (suc (weight a)) 0 bound (y a) ≡ C.inserted (T.Y a))
    (product-value : (p q s r : ℕ) (total : (p + s) + (q + r) ≤ cap)
      (left : p + q ≤ cap) (right : s + r ≤ cap)
      (a : A p q) (b : A s r)
      (c : Cohomology.coHom q ℤ/2 F) (d : Cohomology.coHom r ℤ/2 F)
      (u : Cohomology.coHom p ℤ/2 B) (v : Cohomology.coHom s ℤ/2 B)
      → ordinary p q left a ≡ I.insert p q c u
      → ordinary s r right b ≡ I.insert s r d v
      → ordinary (p + s) (q + r) total (product p q s r total a b)
        ≡ I.insert (p + s) (q + r) (I.fiber-cup q r c d) (I.base-cup p s u v)) where
    private module E = Evaluate.On Index weight A cap unit x y product

    formula : (t : T.Term) (bound : T.p t + T.q t ≤ cap)
      → ordinary (T.p t) (T.q t) bound (E.evaluate t bound) ≡ C.inserted t
    formula T.one bound = unit-value bound
    formula (T.X due a) bound = x-value due a bound
    formula (T.Y a) bound = y-value a bound
    formula (u T.⊗ v) bound = product-value
      (T.p u) (T.q u) (T.p v) (T.q v) bound _ _
      (E.evaluate u _) (E.evaluate v _) (C.fiber u) (C.fiber v) (C.base u) (C.base v)
      (formula u _) (formula v _)
