{-# OPTIONS --safe #-}
module Hopf.MilnorDualCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; _⊕_; isSetBool)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation using (Op; _+A_)
open import Hopf.RelationDual using (Dual)
open Dual
open import Hopf.StableRecognitionIndices using (Adm; evalAdm; sumAdm)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.AdmissibleNormalization using (coverage)
open import Hopf.MilnorFiniteAdmissibles using (finiteAdm; discreteAdm)
open import Hopf.MilnorDyadicTrajectories using (parityCoefficient)
open import Hopf.MilnorAdmissibleTargets using (targets)
open import Hopf.MilnorTriangularLists using (fold; fold-pointwise-add)
import Hopf.MilnorTriangularPairing as Triangle
import Hopf.MilnorFiniteMatrix as Matrix

-- Equality of actual linear functionals needs only admissible spanning.
-- No recognition theorem, independence assumption, or chosen normal
-- form of an operation occurs in this extension step.
equal-on-admissibles : ∀ {n} (f g : Dual n)
  → (∀ I → eval f (evalAdm I) ≡ eval g (evalAdm I))
  → ∀ a → eval f a ≡ eval g a
equal-on-admissibles {n} f g same a = PT.rec (isSetBool _ _)
  (λ { (xs , p) → cong (eval f) (sym p) ∙ onList xs ∙ cong (eval g) p }) (coverage a)
  where
  onList : ∀ (xs : List (Adm n)) → eval f (sumAdm xs) ≡ eval g (sumAdm xs)
  onList [] = nil f ∙ sym (nil g)
  onList (I ∷ xs) = additivity f (evalAdm I) (sumAdm xs)
    ∙ cong₂ _⊕_ (same I) (onList xs) ∙ sym (additivity g (evalAdm I) (sumAdm xs))

module At (n : ℕ) (column : Adm n → Dual n)
  (on-admissible : ∀ I J → eval (column I) (evalAdm J)
    ≡ parityCoefficient (J .fst) (targets (I .fst))) where

  module T = Triangle.Transpose n
  module M = Matrix.Invert (Adm n) (discreteAdm n) (finiteAdm n)
    (λ I J → parityCoefficient (J .fst) (targets (I .fst))) T.separates

  combination : F₂ (Adm n) → Dual n
  eval (combination v) a = fold (λ I → eval (column I) a) v
  additivity (combination v) a b = cong (λ f → fold f v)
    (funExt λ I → additivity (column I) a b)
    ∙ fold-pointwise-add (λ I → eval (column I) a) (λ I → eval (column I) b) v

  combination-on-admissible : ∀ v J → eval (combination v) (evalAdm J) ≡ M.matrix v J
  combination-on-admissible v J = cong (λ f → fold f v) (funExt λ I → on-admissible I J)

  coordinates : Dual n → F₂ (Adm n)
  coordinates f = M.solve (λ J → eval f (evalAdm J))

  represents : ∀ f a → eval (combination (coordinates f)) a ≡ eval f a
  represents f = equal-on-admissibles (combination (coordinates f)) f
    (λ J → combination-on-admissible (coordinates f) J ∙ M.solves (λ I → eval f (evalAdm I)) J)

  unique : ∀ v w → (∀ a → eval (combination v) a ≡ eval (combination w) a) → v ≡ w
  unique v w same = T.separates v w λ J → sym (combination-on-admissible v J)
    ∙ same (evalAdm J) ∙ combination-on-admissible w J
