{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelTermDifferentialSums where

-- Evaluate the explicit finite derivative list in the ACTUAL outgoing
-- module. Every nonzero summand uses its proved two-coordinate shift;
-- the input has one degree of room, so no outgoing summand is cut off.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; map)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionBorelSubbasis using (All)
open import Hopf.StableRecognitionBorelDependentSums using (all-map)
open import Hopf.StableRecognitionBorelTermPropagation using (left-total; right-total)
import Hopf.StableRecognitionBorelDependentSums as Sums
import Hopf.StableRecognitionBorelTerms as Terms
import Hopf.StableRecognitionBorelTermDegrees as Degrees
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridOutgoingInto as Outgoing

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R
    module O = Outgoing.Over R
    module S = Sums.Over R

  module At (Index : Type) (weight : Index → ℕ) (cap s : ℕ) (A : G.Grid)
    (evaluate : (t : Terms.On.Term Index weight)
      → Terms.On.p Index weight t + Terms.On.q Index weight t ≤ cap
      → fst (A (Terms.On.p Index weight t) (Terms.On.q Index weight t))) where
    module T = Terms.On Index weight
    module D = Degrees.On Index weight (suc s)

    Out : T.Term → LeftModule R ℓ-zero
    Out u = G.outgoing s A (T.p u) (T.q u)

    into : (u v : T.Term) → D.Up u v → LeftModuleHom (A (T.p v) (T.q v)) (Out u)
    into u v up = O.into s A (T.p u) (T.q u) (T.p v) (T.q v) (fst up) (snd up)

    entry : (u : T.Term) → suc (T.p u + T.q u) ≤ cap
      → (v : T.Term) → D.Up u v → fst (Out u)
    entry u bound v up = fst (into u v up)
      (evaluate v (D.output-bound cap u v bound up))

    module Sum (u : T.Term) (bound : suc (T.p u + T.q u) ≤ cap) =
      S.At T.Term (D.Up u) (Out u) (entry u bound)

    sum : (u : T.Term) (bound : suc (T.p u + T.q u) ≤ cap)
      → (xs : List T.Term) → All (D.Up u) xs → fst (Out u)
    sum = Sum.sum

    left-bound : (u v : T.Term) → suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap
      → suc (T.p u + T.q u) ≤ cap
    left-bound u v total = ≤-trans (suc-≤-suc (left-total (T.p u) (T.p v) (T.q u) (T.q v))) total

    right-bound : (u v : T.Term) → suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap
      → suc (T.p v + T.q v) ≤ cap
    right-bound u v total = ≤-trans (suc-≤-suc (right-total (T.p u) (T.p v) (T.q u) (T.q v))) total

    module WithOperations
      (lc : (u v : T.Term) → suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap
        → Bilinear (Out u) (A (T.p v) (T.q v)) (Out (u T.⊗ v)))
      (cl : (u v : T.Term) → suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap
        → Bilinear (A (T.p u) (T.q u)) (Out v) (Out (u T.⊗ v)))
      (left-entry : (u v z : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        (up : D.Up u z)
        → Bilinear.value (lc u v total) (entry u (left-bound u v total) z up)
            (evaluate v (<-weaken (right-bound u v total)))
          ≡ entry (u T.⊗ v) total (z T.⊗ v) (D.lift-left u v z up))
      (right-entry : (u v z : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        (up : D.Up v z)
        → Bilinear.value (cl u v total) (evaluate u (<-weaken (left-bound u v total)))
            (entry v (right-bound u v total) z up)
          ≡ entry (u T.⊗ v) total (u T.⊗ z) (D.lift-right u v z up)) where

      left-sum : (u v : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        (xs : List T.Term) (given : All (D.Up u) xs)
        → Bilinear.value (lc u v total) (sum u (left-bound u v total) xs given)
            (evaluate v (<-weaken (right-bound u v total)))
          ≡ sum (u T.⊗ v) total (map (λ z → z T.⊗ v) xs)
            (all-map (λ z → z T.⊗ v) (D.lift-left u v) xs given)
      left-sum u v total xs given = H.value xs given ∙ sym (M.value xs given)
        where
        out-value = λ z up → entry (u T.⊗ v) total (z T.⊗ v) (D.lift-left u v z up)
        module H = S.Hom T.Term (D.Up u) (Out u) (Out (u T.⊗ v))
          (Bilinear.left-map (lc u v total) (evaluate v (<-weaken (right-bound u v total))))
          (entry u (left-bound u v total)) out-value (λ z up → left-entry u v z total up)
        module M = S.Map T.Term T.Term (D.Up u) (D.Up (u T.⊗ v)) (Out (u T.⊗ v))
          (λ z → z T.⊗ v) (D.lift-left u v) out-value (entry (u T.⊗ v) total) (λ z up → refl)

      right-sum : (u v : T.Term) (total : suc (T.p (u T.⊗ v) + T.q (u T.⊗ v)) ≤ cap)
        (xs : List T.Term) (given : All (D.Up v) xs)
        → Bilinear.value (cl u v total) (evaluate u (<-weaken (left-bound u v total)))
            (sum v (right-bound u v total) xs given)
          ≡ sum (u T.⊗ v) total (map (u T.⊗_) xs)
            (all-map (u T.⊗_) (D.lift-right u v) xs given)
      right-sum u v total xs given = H.value xs given ∙ sym (M.value xs given)
        where
        out-value = λ z up → entry (u T.⊗ v) total (u T.⊗ z) (D.lift-right u v z up)
        module H = S.Hom T.Term (D.Up v) (Out v) (Out (u T.⊗ v))
          (Bilinear.right-map (cl u v total) (evaluate u (<-weaken (left-bound u v total))))
          (entry v (right-bound u v total)) out-value (λ z up → right-entry u v z total up)
        module M = S.Map T.Term T.Term (D.Up v) (D.Up (u T.⊗ v)) (Out (u T.⊗ v))
          (u T.⊗_) (D.lift-right u v) out-value (entry (u T.⊗ v) total) (λ z up → refl)
