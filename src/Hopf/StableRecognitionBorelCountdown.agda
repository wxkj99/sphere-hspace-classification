{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelCountdown where

-- Pure finite countdown labels, deletion, grading and termination.
-- Kept separate from homology/module packaging so actual cohomology
-- basis calculations can import just these finite combinatorics.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Hopf.StableRecognitionBorelFinite using (Input; Output)
open import Hopf.StableRecognitionBorelGrading using (Label; Labels; keep; due; marks)
import Hopf.StableRecognitionBorelGrading as Grading
open import Hopf.StableRecognitionBorelSubbasis using (All; all-weaken)

Pool : Type
Pool = List ℕ

label : ℕ → ℕ → Label
label t zero = due
label t (suc e) = keep (t + suc e)

labels : ℕ → Pool → Labels
labels t [] = []
labels t (e ∷ es) = label t e ∷ labels t es

next : Pool → Pool
next [] = []
next (zero ∷ es) = next es
next (suc e ∷ es) = e ∷ next es

advance : ℕ → Pool → Pool
advance zero es = es
advance (suc k) es = next (advance k es)

advance-next : ∀ k es → advance k (next es) ≡ next (advance k es)
advance-next zero es = refl
advance-next (suc k) es = cong next (advance-next k es)

private
  next-small : ∀ k es → All (λ e → e < suc k) es → All (λ e → e < k) (next es)
  next-small k [] small = tt
  next-small k (zero ∷ es) small = next-small k es (snd small)
  next-small k (suc e ∷ es) small = pred-≤-pred (fst small) , next-small k es (snd small)

eventual-empty : ∀ k es → All (λ e → e < k) es → advance k es ≡ []
eventual-empty zero [] small = refl
eventual-empty zero (e ∷ es) small = Empty.rec (¬-<-zero (fst small))
eventual-empty (suc k) es small = sym (advance-next k es)
  ∙ eventual-empty k (next es) (next-small k es small)

budget : Pool → ℕ
budget [] = zero
budget (e ∷ es) = suc e + budget es

budget-bound : (es : Pool) → All (λ e → e < budget es) es
budget-bound [] = tt
budget-bound (e ∷ es) = ≤SumLeft , all-weaken
  (λ x bound → ≤-trans bound ≤SumRight) es (budget-bound es)

next-basis : ∀ t es → Output (marks (labels t es)) → Input (marks (labels (suc t) (next es)))
next-basis t [] x = x
next-basis t (zero ∷ es) x = next-basis t es x
next-basis t (suc e ∷ es) (b , x) = b , next-basis t es x

previous-basis : ∀ t es → Input (marks (labels (suc t) (next es))) → Output (marks (labels t es))
previous-basis t [] x = x
previous-basis t (zero ∷ es) x = previous-basis t es x
previous-basis t (suc e ∷ es) (b , x) = b , previous-basis t es x

next-previous : ∀ t es x → next-basis t es (previous-basis t es x) ≡ x
next-previous t [] x = refl
next-previous t (zero ∷ es) x = next-previous t es x
next-previous t (suc e ∷ es) (b , x) = cong (b ,_) (next-previous t es x)

previous-next : ∀ t es x → previous-basis t es (next-basis t es x) ≡ x
previous-next t [] x = refl
previous-next t (zero ∷ es) x = previous-next t es x
previous-next t (suc e ∷ es) (b , x) = cong (b ,_) (previous-next t es x)

next-basis-iso : ∀ t es → Iso (Output (marks (labels t es))) (Input (marks (labels (suc t) (next es))))
Iso.fun (next-basis-iso t es) = next-basis t es
Iso.inv (next-basis-iso t es) = previous-basis t es
Iso.sec (next-basis-iso t es) = next-previous t es
Iso.ret (next-basis-iso t es) = previous-next t es

private
  label-weight : ∀ t e → Grading.At.weight t (label t e) ≡ t + e
  label-weight t zero = sym (+-zero t)
  label-weight t (suc e) = refl

  remaining-weight : ∀ t e → Grading.At.weight (suc t) (label (suc t) e) ≡ t + suc e
  remaining-weight t e = label-weight (suc t) e ∙ sym (+-suc t e)

next-grade : ∀ t es x
  → (Grading.At.p (suc t) (labels (suc t) (next es)) (next-basis t es x)
        ≡ Grading.At.out-p t (labels t es) x)
    × (Grading.At.q (suc t) (labels (suc t) (next es)) (next-basis t es x)
        ≡ Grading.At.out-q t (labels t es) x)
next-grade t [] x = refl , refl
next-grade t (zero ∷ es) x = next-grade t es x
next-grade t (suc e ∷ es) (b , x) =
  cong₂ _+_ (cong (λ w → Grading.At.factor-p t w b) (remaining-weight t e))
    (fst (next-grade t es x)) ,
  cong₂ _+_ (cong (λ w → Grading.At.factor-q t w b) (remaining-weight t e))
    (snd (next-grade t es x))

