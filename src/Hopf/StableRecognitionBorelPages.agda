{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelPages where

-- Concrete pages of the finite Borel model.  At page r=t+1 an offset e
-- denotes a factor of fiber weight t+e.  Zero offsets are due now;
-- the next page deletes them and decreases positive offsets.  The
-- underlying factors keep every power of Y at every stage.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module using (LeftModuleEquiv; compLeftModuleHom)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelFactor using (Basis)
open import Hopf.StableRecognitionBorelFinite using (Input; Output)
open import Hopf.StableRecognitionBorelGrading using (Label; Labels; keep; due; marks)
import Hopf.StableRecognitionBorelGrading as Grading
open import Hopf.StableRecognitionBorelSubbasis using (All; all-weaken)
open import Hopf.StableRecognitionBorelLinear using (zeroF)
import Hopf.StableRecognitionBorelEmpty as EmptyBasis
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelGradedHomology as Homology
import Hopf.StableRecognitionBorelBasisEquivalence as Reindex

open import Hopf.StableRecognitionBorelCountdown public

module Step (t : ℕ) (es : Pool) (p q : ℕ) where
  module Current = Homology.At t (labels t es) p q
  module Next = Graded.At (suc t) (labels (suc t) (next es)) p q
  private
    module G = Grading.At t
    module G' = Grading.At (suc t)

    previous-grade : ∀ x
      → (G.out-p (labels t es) (previous-basis t es x) ≡ G'.p (labels (suc t) (next es)) x)
        × (G.out-q (labels t es) (previous-basis t es x) ≡ G'.q (labels (suc t) (next es)) x)
    previous-grade x =
      (sym (fst (next-grade t es (previous-basis t es x)))
        ∙ cong (G'.p (labels (suc t) (next es))) (next-previous t es x)) ,
      (sym (snd (next-grade t es (previous-basis t es x)))
        ∙ cong (G'.q (labels (suc t) (next es))) (next-previous t es x))

  remaining-next-iso : Iso Current.W.B.Basis Next.C.Basis
  Iso.fun remaining-next-iso (x , a , b) = next-basis t es x ,
    (fst (next-grade t es x) ∙ a) , (snd (next-grade t es x) ∙ b)
  Iso.inv remaining-next-iso (x , a , b) = previous-basis t es x ,
    (fst (previous-grade x) ∙ a) , (snd (previous-grade x) ∙ b)
  Iso.sec remaining-next-iso (x , a , b) = Σ≡Prop
    (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) (next-previous t es x)
  Iso.ret remaining-next-iso (x , a , b) = Σ≡Prop
    (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) (previous-next t es x)

  module Renaming = Reindex.On remaining-next-iso

  next-page-equivalence : LeftModuleEquiv Current.H.H-module (Homology.freeModule Next.C.Basis)
  fst next-page-equivalence = compEquiv (fst Current.homology-module-equivalence) (fst Renaming.module-equivalence)
  snd next-page-equivalence = snd (compLeftModuleHom Current.coordinates-linear (Homology.module-map Renaming.forward))

-- Page 0 here is the ordinary E_2 page, with differential bidegree
-- (2,-1).  Later pages remove exactly the factors that have expired.
module Model (pool : Pool) where
  offsets : ℕ → Pool
  offsets k = advance k pool

  module Cell (k p q : ℕ) = Homology.At (suc k) (labels (suc k) (offsets k)) p q
  module Transition (k p q : ℕ) = Step (suc k) (offsets k) p q

  page : (k p q : ℕ) → Type
  page k p q = F₂ (Cell.W.C.Basis k p q)

  stabilizes : ∀ K → All (λ e → e < K) pool → offsets K ≡ []
  stabilizes K small = eventual-empty K pool small

  terminal : offsets (budget pool) ≡ []
  terminal = stabilizes (budget pool) (budget-bound pool)

  terminal-basis-iso : ∀ p q → Iso (Cell.W.C.Basis (budget pool) p q)
    (Σ[ u ∈ Unit ] ((zero ≡ p) × (zero ≡ q)))
  terminal-basis-iso p q = equivToIso (pathToEquiv (cong
    (λ es → Graded.At.C.Basis (suc (budget pool)) (labels (suc (budget pool)) es) p q) terminal))

  terminal-positive-zero : ∀ p q → 0 < p + q → (v : page (budget pool) p q) → v ≡ zeroF
  terminal-positive-zero p q positive = EmptyBasis.collapse impossible
    where
    impossible : Cell.W.C.Basis (budget pool) p q → Empty.⊥
    impossible x = Empty.rec (¬-<-zero (subst (0 <_)
      (cong₂ _+_ (sym (fst grade)) (sym (snd grade))) positive))
      where
      grade = snd (Iso.fun (terminal-basis-iso p q) x)
