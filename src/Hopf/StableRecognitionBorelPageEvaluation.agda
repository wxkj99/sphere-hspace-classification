{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPageEvaluation where

-- Actual Phi_r from a supplied finite-window geometric multiplication.
-- All other data are already fixed: the actual finite pool, original
-- theta survivors, actual (0,0) unit, exact bidegree transport, and the
-- original F2 linear extension into the actual selected E page.
-- This defines Phi_r; its differential/next laws are separate proofs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualWords as Words
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionBorelPageExtension as Extend
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelTermEvaluation as TermEvaluation

private
  choose : {P A : Type} → Dec P → (P → A) → A → A
  choose (yes p) value fallback = value p
  choose (no bad) value fallback = fallback

  choose-present : {P A : Type} (prop : isProp P) (d : Dec P) (value : P → A) (fallback : A) (p : P)
    → choose d value fallback ≡ value p
  choose-present prop (yes actual) value fallback p = cong value (prop actual p)
  choose-present prop (no bad) value fallback p = Empty.rec (bad p)

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ) (pages : k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module W = Words.At m positive Q
    module N = Names.At m positive Q
    module T = Named.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module M = Model.Model A.B.pool
    module G = Grid.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing

  -- Only products whose OUTPUT total degree lies in the real finite
  -- collar are requested. No global fixed-offset multiplication occurs.
  Products : Type
  Products = (p q p' q' : ℕ) → (p + p') + (q + q') ≤ guard D
    → Bilinear (P.page k p q) (P.page k p' q') (P.page k (p + p') (q + q'))

  x-value : (a : A.Index) → fst (P.page k 0 (A.fiber-weight a))
  x-value a = choose (≤Dec k (A.offset a)) (W.Factor.pool-source-family a k)
    (LeftModuleStr.0m (snd (P.page k 0 (A.fiber-weight a))))

  y-value : (a : A.Index) → fst (P.page k (suc (A.fiber-weight a)) 0)
  y-value a = choose (≤Dec k (A.offset a)) (W.Factor.pool-target-family a k)
    (LeftModuleStr.0m (snd (P.page k (suc (A.fiber-weight a)) 0)))

  x-active : (a : A.Index) (bound : k ≤ A.offset a)
    → x-value a ≡ W.Factor.pool-source-family a k bound
  x-active a bound = choose-present isProp≤ (≤Dec k (A.offset a)) (W.Factor.pool-source-family a k) _ bound

  y-active : (a : A.Index) (bound : k ≤ A.offset a)
    → y-value a ≡ W.Factor.pool-target-family a k bound
  y-active a bound = choose-present isProp≤ (≤Dec k (A.offset a)) (W.Factor.pool-target-family a k) _ bound

  module WithProducts (products : Products) where
    private
      module Value = TermEvaluation.On A.Index A.fiber-weight
        (λ p q → fst (P.page k p q)) (guard D)
        (Units.At.unit m positive D k pages) x-value y-value
        (λ p q p' q' total → Bilinear.value (products p q p' q' total))

    evaluate : (t : T.T.Term) → T.T.p t + T.T.q t ≤ guard D → fst (P.page k (T.T.p t) (T.T.q t))
    evaluate = Value.evaluate

    module WithUnit
      (left-unit : (p q : ℕ) (total : p + q ≤ guard D) (v : fst (P.page k p q))
        → Bilinear.value (products 0 0 p q total) (Units.At.unit m positive D k pages) v ≡ v) where
      -- Consumes NamedTerms.actual-next-expression.  Only left units
      -- and irrelevant due flags change, with explicit degree paths.
      open Value.WithUnit left-unit public using (same; packed-same)

    module Cell (p q : ℕ) (total : p + q ≤ guard D) where
      private
        es = Count.advance k A.B.pool
        names = N.remaining k
      module C = Graded.At (suc k) (Count.labels (suc k) es) p q

      p-position : (b : C.C.Basis) → T.T.p (T.actual k (fst b)) ≡ p
      p-position b = T.expression-p k es names (fst b) ∙ fst (snd b)

      q-position : (b : C.C.Basis) → T.T.q (T.actual k (fst b)) ≡ q
      q-position b = T.expression-q k es names (fst b) ∙ snd (snd b)

      expression-bound : (b : C.C.Basis) → T.T.p (T.actual k (fst b)) + T.T.q (T.actual k (fst b)) ≤ guard D
      expression-bound b = subst (_≤ guard D) (sym (cong₂ _+_ (p-position b) (q-position b))) total

      value : C.C.Basis → fst (P.page k p q)
      value b = subst2 (λ u v → fst (P.page k u v)) (p-position b) (q-position b)
        (evaluate (T.actual k (fst b)) (expression-bound b))

      private
        module Linear = Extend.Geometric (typ B) (Path.At.Fiber B) D k p q C.C.Basis value

      map : LeftModuleHom (M.page k p q) (P.page k p q)
      map = Linear.hom

      on-single : (b : C.C.Basis) → fst map (single b) ≡ value b
      on-single = Linear.on-single

    map : G.GridMap (M.page k) (P.page k)
    map p q = choose (≤Dec (p + q) (guard D)) (Cell.map p q)
      (zeroHom {R = Integral.ℤRing})

    map-bounded : (p q : ℕ) (total : p + q ≤ guard D)
      → map p q ≡ Cell.map p q total
    map-bounded p q total = choose-present isProp≤ (≤Dec (p + q) (guard D)) (Cell.map p q)
      (zeroHom {R = Integral.ℤRing}) total

    comparison : G.Comparison
    comparison .G.Comparison.source = M.page k
    comparison .G.Comparison.target = P.page k
    comparison .G.Comparison.map = map
