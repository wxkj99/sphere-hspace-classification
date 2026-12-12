{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelNamedTermValidity where

-- The actual countdown quotation has the correct due flags.  A false
-- X is strictly precritical, a true X is exactly critical, and every Y
-- is still present.  These are proved from its retained original name.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
open import Hopf.StableRecognitionBorelFinite using (Input)
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrading as Grade
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelNamedTerms as Terms
import Hopf.StableRecognitionBorelTermDegrees as Degrees

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ) where
  private
    module A = Pool.At m positive Q
    module N = Names.At m positive Q
    module T = Terms.At m positive Q
  module G = Degrees.On A.Index A.fiber-weight (suc k)

  FlagReady : Bool → A.Index → Type
  FlagReady false a = k < A.offset a
  FlagReady true a = A.offset a ≡ k

  Ready : T.T.Term → Type
  Ready T.T.one = Unit
  Ready (T.T.X due a) = FlagReady due a
  Ready (T.T.Y a) = k ≤ A.offset a
  Ready (u T.T.⊗ v) = Ready u × Ready v

  graded : (u : T.T.Term) → Ready u → G.Graded u
  graded T.T.one ready = tt
  graded (T.T.X false a) ready = tt
  graded (T.T.X true a) ready = sym (A.offset-weight a) ∙ cong suc ready
  graded (T.T.Y a) ready = tt
  graded (u T.T.⊗ v) ready = graded u (fst ready) , graded v (snd ready)

  flag-active : (due : Bool) (a : A.Index) → FlagReady due a → k ≤ A.offset a
  flag-active false a ready = <-weaken ready
  flag-active true a ready = subst (k ≤_) (sym ready) ≤-refl

  power-ready : (a : A.Index) (j : ℕ) → k ≤ A.offset a → Ready (T.T.y-power a j)
  power-ready a zero active = tt
  power-ready a (suc j) active = active , power-ready a j active

  factor-ready : (due : Bool) (a : A.Index) (b : Basis)
    → FlagReady due a → Ready (T.T.factor due a b)
  factor-ready due a (power j) ready = power-ready a j (flag-active due a ready)
  factor-ready due a (mixed j) ready = ready , power-ready a j (flag-active due a ready)

  expression-ready : (es : Count.Pool) (names : N.Names.Names k es)
    (b : Input (Grade.marks (Count.labels (suc k) es)))
    → Ready (T.expression k es names b)
  expression-ready [] names b = tt
  expression-ready (zero ∷ es) (entry , names) (b , x) =
    factor-ready true (fst entry) b (N.Names.due-now k entry) , expression-ready es names x
  expression-ready (suc e ∷ es) (entry , names) (b , x) =
    factor-ready false (fst entry) b (N.Names.pending k e entry) , expression-ready es names x

  actual-ready : (b : Input (Grade.marks (Count.labels (suc k) (Count.advance k A.B.pool))))
    → Ready (T.actual k b)
  actual-ready = expression-ready (Count.advance k A.B.pool) (N.remaining k)

  actual-graded : (b : Input (Grade.marks (Count.labels (suc k) (Count.advance k A.B.pool))))
    → G.Graded (T.actual k b)
  actual-graded b = graded (T.actual k b) (actual-ready b)
