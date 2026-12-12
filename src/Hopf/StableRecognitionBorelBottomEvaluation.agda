{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelBottomEvaluation where

-- Additivity of the already aligned ACTUAL Y-monomial evaluation.
-- Its triangle to the specified chi and its actual generator product
-- interpretation are inherited, not replaced by a new chosen map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognition using (K; χ; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
import Hopf.StableRecognitionBorelActualBasis as Actual
import Hopf.StableRecognitionFiniteFiberCoordinates as Fiber
import Hopf.StableRecognitionFreeFiniteCoordinates as Free

module AnyDegree (m : ℕ) (positive : 0 < m) (Q p : ℕ) where
  module A = Actual.At m positive Q
  module V = A.AnyDegree p
  module Original = Fiber.Evaluation (suc m) p

  private
    plus = E._+ₕ_ {n = p} {G = ℤ/2} {A = K (suc m)}

    reindex-add : ∀ u v → V.original-sum (u ⊕ v)
      ≡ V.original-sum u ⊕ V.original-sum v
    reindex-add u v = cong (Iso.fun V.Eval.basis-iso)
      (Free.relabel-add V.y-monomial u v)
      ∙ Free.relabel-add (Iso.fun (A.Y.monomial-iso p))
        (V.y-sum u) (V.y-sum v)

  add : ∀ u v → V.evaluate (u ⊕ v) ≡ plus (V.evaluate u) (V.evaluate v)
  add u v = V.triangle (u ⊕ v) ∙ cong (χ (suc m) p) (reindex-add u v)
    ∙ Original.add (V.original-sum u) (V.original-sum v)
    ∙ cong₂ plus (sym (V.triangle u)) (sym (V.triangle v))

  hom : AbGroupHom (freeGroup (A.BottomBasis p)) (E.coHomGr p ℤ/2 (K (suc m)))
  fst hom = V.evaluate
  snd hom = makeIsGroupHom add

  on-single : (b : A.BottomBasis p)
    → V.evaluate (single b) ≡ classOf (V.original-monomial b)
  on-single b = V.triangle (single b)
    ∙ Original.on-single (Iso.fun (A.Y.monomial-iso p) (V.y-monomial b))
    ∙ cong classOf (Iso.sec (A.Y.monomial-iso p) (V.original-monomial b))

module At (m : ℕ) (positive : 0 < m) (Q p : ℕ) (bound : p ≤ suc Q) where
  open AnyDegree m positive Q p public
  module Bounded = A.Degree p bound

  bounded-evaluation : ∀ v → V.evaluate v ≡ Bounded.evaluate v
  bounded-evaluation v = refl

  bounded-monomial : ∀ b → V.original-monomial b ≡ Iso.fun (A.bottom-basis-iso p bound) b
  bounded-monomial b = refl
