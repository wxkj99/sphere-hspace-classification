{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualLowerSquare where

-- The same actual Phi commutes with the original model/geometric
-- outgoing differential.  The finite Leibniz list is identified with
-- the literal graded model list before linear extension.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.List.Properties using (map-∘)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetQuotients as Q
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBorelLinear using (single; run)
open import Hopf.StableRecognitionBorelSubbasis using (All)
open import Hopf.StableRecognitionBorelDependentSums using (all-map; all-prop)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelNamedTermValidity as Validity
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelActualTermDifferential as Differential
import Hopf.StableRecognitionBorelTermDifferentialSums as TermSums
import Hopf.StableRecognitionBorelDifferentialBasisTerms as BasisTerms
import Hopf.StableRecognitionBorelOutgoingBasisEvaluation as Outgoing
import Hopf.StableRecognitionBorelDependentSums as Sums
import Hopf.StableRecognitionBorelDifferentialDegreeCoordinates as DownCoordinates
import Hopf.StableRecognitionLinearCoordinateComposition as LinearCoordinates
import Hopf.StableRecognitionBorelPageExtension as Extend

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) (p q : ℕ) (total : suc (p + q) ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module M = Model.Model A.B.pool
    module W = M.Page.Cell k p q
    module C = M.Page.Coordinate k p q
    es = Count.advance k A.B.pool
    ls = Count.labels (suc k) es
    module Basis = BasisTerms.At k ls p q
    module N = Names.At m positive Q
    module T = Named.At m positive Q
    module Valid = Validity.At m positive Q k
    module Phi = Actual.At m positive Q k (<-weaken pages)
    module Current = Phi.Cell p q (<-weaken total)
    module Target = P.Step k p q pages (<-weaken total)
    module Out = Outgoing.At m positive Q k pages p q total
    module G = Grid.FiniteGrid Integral.ℤRing
    module S = TermSums.Over.At Integral.ℤRing A.Index A.fiber-weight (guard D) k (P.page k) Phi.evaluate
    module Sum = Sums.Over Integral.ℤRing
    module Delta = Differential.At m positive Q k pages
    module Coordinates = DownCoordinates.Over.At Integral.ℤRing (guard D) k (P.page k)
      (λ p q bound → P.Step.differential k p q pages bound)
    module Linear = LinearCoordinates.Over {R = Integral.ℤRing}

    expression : W.C.Basis → T.T.Term
    expression b = T.actual k (fst b)

    output-expression : W.R.Basis → T.T.Term
    output-expression z = T.actual k (fst z)

    up : (b : W.C.Basis) (z : W.R.Basis) → S.D.Up (expression b) (output-expression z)
    up b z =
      (T.expression-p k es (N.remaining k) (fst z) ∙ fst (snd z)
        ∙ cong (_+ suc (suc k)) (sym (Current.p-position b)))
      , (cong (_+ suc k) (T.expression-q k es (N.remaining k) (fst z))
        ∙ snd (snd z) ∙ sym (Current.q-position b))

    list-path : (b : W.C.Basis) → T.T.d (expression b) ≡ map output-expression (Basis.terms b)
    list-path b = T.derivative-expression k es (N.remaining k) (fst b)
      ∙ cong (map (T.actual k)) (sym (Basis.terms-underlying b))
      ∙ map-∘ (T.actual k) fst (Basis.terms b)

    all-unit : (zs : List W.R.Basis) → All (λ _ → Unit) zs
    all-unit [] = tt
    all-unit (z ∷ zs) = tt , all-unit zs

    module Before (b : W.C.Basis) = Sum.At W.R.Basis (λ _ → Unit) (S.Out (expression b))
      (λ z _ → S.entry (expression b) (Out.term-bound b) (output-expression z) (up b z))
    module After = Sum.At W.R.Basis (λ _ → Unit) (G.outgoing k (P.page k) p q) (λ z _ → Out.value z)
    module Map (b : W.C.Basis) = Sum.Map W.R.Basis T.T.Term (λ _ → Unit)
      (S.D.Up (expression b)) (S.Out (expression b)) output-expression (λ z _ → up b z)
      (λ z _ → S.entry (expression b) (Out.term-bound b) (output-expression z) (up b z))
      (S.entry (expression b) (Out.term-bound b)) (λ z witness → refl)

    lower-path : (b : W.C.Basis) → S.Out (expression b) ≡ G.outgoing k (P.page k) p q
    lower-path b = cong₂ (G.outgoing k (P.page k)) (Current.p-position b) (Current.q-position b)

    lower-coordinate : (b : W.C.Basis)
      → LeftModuleHom (S.Out (expression b)) (G.outgoing k (P.page k) p q)
    lower-coordinate b = LinearIso.forward (path-iso (lower-path b))

    module Move (b : W.C.Basis) = Sum.Hom W.R.Basis (λ _ → Unit)
      (S.Out (expression b)) (G.outgoing k (P.page k) p q) (lower-coordinate b)
      (λ z _ → S.entry (expression b) (Out.term-bound b) (output-expression z) (up b z))
      (λ z _ → Out.value z)
      (λ z witness → Linear.as-subst (lower-path b) _ ∙ Out.entry-coordinate b z (up b z))

    sum-list : (b : W.C.Basis)
      → S.sum (expression b) (Out.term-bound b) (T.T.d (expression b))
          (S.D.d-grade (expression b) (Valid.actual-graded (fst b)))
        ≡ Before.sum b (Basis.terms b) (all-unit (Basis.terms b))
    sum-list b = cong (λ z → S.sum (expression b) (Out.term-bound b) (fst z) (snd z)) path
      ∙ Map.value b (Basis.terms b) (all-unit (Basis.terms b))
      where
      path : Path (Σ (List T.T.Term) (All (S.D.Up (expression b))))
        (T.T.d (expression b) , S.D.d-grade (expression b) (Valid.actual-graded (fst b)))
        (map output-expression (Basis.terms b) ,
          all-map output-expression (λ z _ → up b z) (Basis.terms b) (all-unit (Basis.terms b)))
      path = ΣPathP (list-path b , isProp→PathP
        (λ i → all-prop (S.D.up-prop (expression b)) (list-path b i)) _ _)

    raw-formula : (b : W.C.Basis)
      → fst (Window.down (P.Step.Concrete.actual-window k (T.T.p (expression b)) (T.T.q (expression b))
          pages (Current.expression-bound b)))
          (Phi.evaluate (expression b) (Current.expression-bound b))
        ≡ S.sum (expression b) (Out.term-bound b) (T.T.d (expression b))
          (S.D.d-grade (expression b) (Valid.actual-graded (fst b)))
    raw-formula b = cong (λ bound → fst (Window.down (P.Step.Concrete.actual-window k
        (T.T.p (expression b)) (T.T.q (expression b)) pages bound)) (Phi.evaluate (expression b) bound))
        (isProp≤ (Current.expression-bound b) (<-weaken (Out.term-bound b)))
      ∙ Delta.formula (expression b) (Valid.actual-ready (fst b)) (Out.term-bound b)

    to-sum : (b : W.C.Basis)
      → fst (Window.down Target.Concrete.actual-window) (Current.value b)
        ≡ After.sum (Basis.terms b) (all-unit (Basis.terms b))
    to-sum b = Coordinates.value (T.T.p (expression b)) (T.T.q (expression b)) p q
        (Current.expression-bound b) (<-weaken total) (Current.p-position b) (Current.q-position b)
        (Phi.evaluate (expression b) (Current.expression-bound b))
      ∙ cong (subst2 (λ p q → fst (G.outgoing k (P.page k) p q)) (Current.p-position b) (Current.q-position b))
          (raw-formula b)
      ∙ sym (Linear.as-subst (lower-path b) _)
      ∙ cong (fst (lower-coordinate b)) (sum-list b)
      ∙ Move.value b (Basis.terms b) (all-unit (Basis.terms b))

    model-list : (zs : List W.R.Basis)
      → fst Out.lower-map Q.[ zs ] ≡ After.sum zs (all-unit zs)
    model-list [] = IsLeftModuleHom.pres0 (snd Out.lower-map)
    model-list (z ∷ zs) = IsLeftModuleHom.pres+ (snd Out.lower-map) (single z) Q.[ zs ]
      ∙ cong₂ (LeftModuleStr._+_ (snd (G.outgoing k (P.page k) p q))) (Out.on-single z) (model-list zs)

  basis-square : (b : W.C.Basis)
    → fst (Window.down Target.Concrete.actual-window) (Current.value b)
      ≡ fst (G.outgoing-map k Phi.map p q) (fst (G.Differential.down (M.differential k p q)) (single b))
  basis-square b = to-sum b ∙ sym (cong (fst Out.lower-map) (Basis.value b) ∙ model-list (Basis.terms b))

  private
    linear-square : (v : fst (M.page k p q))
      → fst (Window.down Target.Concrete.actual-window) (fst Current.map v)
        ≡ fst (G.outgoing-map k Phi.map p q) (fst (G.Differential.down (M.differential k p q)) v)
    linear-square = Extend.linear-ext
      (compLeftModuleHom Current.map (Window.down Target.Concrete.actual-window))
      (compLeftModuleHom (G.Differential.down (M.differential k p q)) (G.outgoing-map k Phi.map p q))
      (λ b → cong (fst (Window.down Target.Concrete.actual-window)) (Current.on-single b) ∙ basis-square b)

  lower-square : (bound : p + q ≤ guard D) (v : fst (M.page k p q))
    → fst (G.outgoing-map k Phi.map p q) (fst (G.Differential.down (M.differential k p q)) v)
      ≡ fst (Window.down (P.Step.Concrete.actual-window k p q pages bound)) (fst (Phi.map p q) v)
  lower-square bound v = sym (linear-square v)
    ∙ cong (fst (Window.down Target.Concrete.actual-window))
      (sym (cong (λ f → fst f v) (Phi.map-bounded p q (<-weaken total))))
    ∙ cong (λ bound → fst (Window.down (P.Step.Concrete.actual-window k p q pages bound)) (fst (Phi.map p q) v))
      (isProp≤ (<-weaken total) bound)
