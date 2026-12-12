{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialNamedProducts where

-- Expand the SAME named initial tensor into its ordinary base and
-- fibre products, keeping the original pool order.  This lemma makes
-- no enumeration change and assumes no initial comparison formula.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Hopf.StableRecognition using (K; generator)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualBasis as Basis
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelTensorCoordinates as Tensor
import Hopf.StableRecognitionBorelGrading as Grade
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelTermCohomology as Classes
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionBorelBitProduct as Bits

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module A = Pool.At m positive Q
    module Y = Basis.At m positive Q
    module N = Names.At m positive Q
    module T = Named.At m positive Q
    module C = Tensor.Family A.Index A.number A.enumeration A.offset
    module TB = Total.On (K (suc m))
    module TF = Total.On (K m)
    module FP = Bits.At (K m)

  x-class : (a : A.Index) → Cohomology.coHom (A.fiber-weight a) ℤ/2 (K m)
  x-class a = Powers.Powers.dyadic (K m) (fst (fst (A.dyadic-index a))) _
    (generator (snd (fst (A.dyadic-index a))))

  y-class : (a : A.Index) → Cohomology.coHom (suc (A.fiber-weight a)) ℤ/2 (K (suc m))
  y-class a = Powers.Successor.higher-class m positive
    (fst (fst (A.dyadic-index a))) (snd (fst (A.dyadic-index a)))

  private
    module V = Classes.On A.Index A.fiber-weight (K (suc m)) (K m) x-class y-class

  open V public using (base; fiber)

  choose : Bool → TF.Total → TF.Total
  choose = FP.choose

  fiber-product : (n : ℕ) → (Fin.Fin n → A.Index) → (Fin.Fin n → Bool) → TF.Total
  fiber-product n name c = FP.product n (λ i → choose (c i) (TF.embed (x-class (name i))))

  private
    factor-exponent : (j : ℕ) (bit : Bool) → V.exponent (Tensor.factor j bit) ≡ j
    factor-exponent j false = refl
    factor-exponent j true = refl

    factor-fiber : (a : A.Index) (j : ℕ) (bit : Bool)
      → V.fiber-factor-value a (Tensor.factor j bit) ≡ choose bit (TF.embed (x-class a))
    factor-fiber a j false = refl
    factor-fiber a j true = refl

    expression : (n : ℕ) (name : Fin.Fin n → A.Index)
      → (Fin.Fin n → ℕ) → (Fin.Fin n → Bool) → T.T.Term
    expression n name e c = T.expression 0 (A.B.pool-for n name) (N.initial-for n name)
      (C.assemble n name e c)

  base-assemble : (n : ℕ) (name : Fin.Fin n → A.Index)
    (e : Fin.Fin n → ℕ) (c : Fin.Fin n → Bool)
    → TB.embed (base (expression n name e c)) ≡ Y.y-product n name e
  base-assemble zero name e c = V.base-one
  base-assemble (suc n) name e c = V.base-tensor _ _
    ∙ cong₂ TB._⊗_
      (V.base-factor (Grade.mark (Count.label 1 (A.offset (name (inl tt)))))
        (name (inl tt)) (Tensor.factor (e (inl tt)) (c (inl tt)))
        ∙ cong (λ j → TB.power j (TB.embed (y-class (name (inl tt)))))
          (factor-exponent (e (inl tt)) (c (inl tt))))
      (base-assemble n (λ i → name (inr i)) (λ i → e (inr i)) (λ i → c (inr i)))

  fiber-assemble : (n : ℕ) (name : Fin.Fin n → A.Index)
    (e : Fin.Fin n → ℕ) (c : Fin.Fin n → Bool)
    → TF.embed (fiber (expression n name e c)) ≡ fiber-product n name c
  fiber-assemble zero name e c = V.fiber-one
  fiber-assemble (suc n) name e c = V.fiber-tensor _ _
    ∙ cong₂ TF._⊗_
      (V.fiber-factor (Grade.mark (Count.label 1 (A.offset (name (inl tt)))))
        (name (inl tt)) (Tensor.factor (e (inl tt)) (c (inl tt)))
        ∙ factor-fiber (name (inl tt)) (e (inl tt)) (c (inl tt)))
      (fiber-assemble n (λ i → name (inr i)) (λ i → e (inr i)) (λ i → c (inr i)))

  base-value : (e : A.Index → ℕ) (c : A.Index → Bool)
    → TB.embed (base (T.actual 0 (C.from-coordinates (e , c))))
      ≡ Y.y-product A.number A.B.name (λ i → e (A.B.name i))
  base-value e c = base-assemble A.number A.B.name
    (λ i → e (A.B.name i)) (λ i → c (A.B.name i))

  fiber-value : (e : A.Index → ℕ) (c : A.Index → Bool)
    → TF.embed (fiber (T.actual 0 (C.from-coordinates (e , c))))
      ≡ fiber-product A.number A.B.name (λ i → c (A.B.name i))
  fiber-value e c = fiber-assemble A.number A.B.name
    (λ i → e (A.B.name i)) (λ i → c (A.B.name i))
