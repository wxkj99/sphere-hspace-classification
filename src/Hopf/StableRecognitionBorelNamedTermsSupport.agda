{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelNamedTermsSupport where

-- Every atom of an actual remaining basis still belongs to the actual
-- active factor family. Every nonzero Leibniz term has total degree
-- exactly one higher. Thus total D needs only the genuine D+1 collar.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
open import Hopf.StableRecognitionBorelFinite using (Input; Output)
open import Hopf.StableRecognitionBorelSubbasis using (All)
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrading as Grade
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedFactors as Names
import Hopf.StableRecognitionBorelNamedTerms as Terms

private
  all-map : {A B : Type} (f : A → B) {P : A → Type} {Q : B → Type}
    → ((x : A) → P x → Q (f x)) → (xs : List A) → All P xs → All Q (map f xs)
  all-map f prove [] all = tt
  all-map f prove (x ∷ xs) all = prove x (fst all) , all-map f prove xs (snd all)

  shift-total : (p t q : ℕ) → (p + suc t) + q ≡ suc (p + (q + t))
  shift-total p t q = solveℕ!

  differential-total : (t : ℕ) (ls : Grade.Labels) (x y : Input (Grade.marks ls))
    → Grade.At.Up t ls x y
    → Grade.At.p t ls y + Grade.At.q t ls y ≡ suc (Grade.At.p t ls x + Grade.At.q t ls x)
  differential-total t ls x y up = cong (_+ Grade.At.q t ls y) (fst up)
    ∙ shift-total (Grade.At.p t ls x) t (Grade.At.q t ls y)
    ∙ cong (λ q → suc (Grade.At.p t ls x + q)) (sym (snd up))

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module P = Pool.At m positive Q
    module N = Names.At m positive Q
  module T = Terms.At m positive Q

  Active : ℕ → T.T.Term → Type
  Active k T.T.one = Unit
  Active k (T.T.X due a) = k ≤ P.offset a
  Active k (T.T.Y a) = k ≤ P.offset a
  Active k (u T.T.⊗ v) = Active k u × Active k v

  active-power : (k : ℕ) (a : P.Index) (j : ℕ) → k ≤ P.offset a → Active k (T.T.y-power a j)
  active-power k a zero bound = tt
  active-power k a (suc j) bound = bound , active-power k a j bound

  active-factor : (k : ℕ) (due : Bool) (a : P.Index) (b : Basis)
    → k ≤ P.offset a → Active k (T.T.factor due a b)
  active-factor k due a (power j) bound = active-power k a j bound
  active-factor k due a (mixed j) bound = bound , active-power k a j bound

  active-expression : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Input (Grade.marks (Count.labels (suc k) es))) → Active k (T.expression k es names b)
  active-expression k [] names b = tt
  active-expression k (e ∷ es) (entry , names) (b , x) =
    active-factor k (Grade.mark (Count.label (suc k) e)) (fst entry) b (N.Names.active k e entry)
      , active-expression k es names x

  actual-active : (k : ℕ) (b : Input (Grade.marks (Count.labels (suc k) (Count.advance k P.B.pool))))
    → Active k (T.actual k b)
  actual-active k = active-expression k (Count.advance k P.B.pool) (N.remaining k)

  -- The specified representatives of the NEXT page contain only
  -- strictly later factors.  Their present atoms therefore have the
  -- already proved native cycle and H-next data from ActualWords.
  retained-expression : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Output (Grade.marks (Count.labels (suc k) es)))
    → Active (suc k) (T.expression k es names
      (Grade.At.insert-basis (suc k) (Count.labels (suc k) es) b))
  retained-expression k [] names b = tt
  retained-expression k (zero ∷ es) (entry , names) b =
    tt , retained-expression k es names b
  retained-expression k (suc e ∷ es) (entry , names) (b , x) =
    active-factor (suc k) false (fst entry) b (N.Names.pending k e entry)
      , retained-expression k es names x

  actual-retained : (k : ℕ)
    (b : Output (Grade.marks (Count.labels (suc k) (Count.advance k P.B.pool))))
    → Active (suc k) (T.actual k (Grade.At.insert-basis (suc k)
      (Count.labels (suc k) (Count.advance k P.B.pool)) b))
  actual-retained k = retained-expression k (Count.advance k P.B.pool) (N.remaining k)

  differential-bound : (k : ℕ) (es : Count.Pool) (names : N.Names.Names k es)
    (b : Input (Grade.marks (Count.labels (suc k) es))) (cap : ℕ)
    → Grade.At.p (suc k) (Count.labels (suc k) es) b + Grade.At.q (suc k) (Count.labels (suc k) es) b ≤ cap
    → All (λ t → T.T.p t + T.T.q t ≤ suc cap) (T.T.d (T.expression k es names b))
  differential-bound k es names b cap bound =
    subst (All (λ t → T.T.p t + T.T.q t ≤ suc cap)) (sym (T.derivative-expression k es names b))
      (all-map (T.expression k es names) term-bound (G.d-terms ls b) (G.d-grade ls b))
    where
    module G = Grade.At (suc k)
    ls = Count.labels (suc k) es
    term-bound : (y : Input (Grade.marks ls)) → G.Up ls b y
      → T.T.p (T.expression k es names y) + T.T.q (T.expression k es names y) ≤ suc cap
    term-bound y up = subst (_≤ suc cap)
      (sym (cong₂ _+_ (T.expression-p k es names y) (T.expression-q k es names y)
        ∙ differential-total (suc k) ls b y up))
      (suc-≤-suc bound)
