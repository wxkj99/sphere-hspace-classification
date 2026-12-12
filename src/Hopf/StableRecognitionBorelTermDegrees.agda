{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelTermDegrees where

-- Relational bidegrees of the explicit Leibniz term list.  A due X
-- has weight t, hence d shifts (p,q) to (p+t+1,q-t).  No subtraction
-- is used; every nonzero derivative term has total degree exactly +1.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; map; _++_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionBorelSubbasis using (All; all-weaken)
import Hopf.StableRecognitionBorelTerms as Terms

private
  all-map : {A B : Type} (f : A → B) {P : A → Type} {Q : B → Type}
    → ((a : A) → P a → Q (f a)) → (xs : List A) → All P xs → All Q (map f xs)
  all-map f prove [] given = tt
  all-map f prove (x ∷ xs) given = prove x (fst given) , all-map f prove xs (snd given)

  all-append : {A : Type} {P : A → Type} (xs ys : List A)
    → All P xs → All P ys → All P (xs ++ ys)
  all-append [] ys left right = right
  all-append (x ∷ xs) ys left right = fst left , all-append xs ys (snd left) right

  p-left : (p r t : ℕ) → (p + suc t) + r ≡ (p + r) + suc t
  p-left p r t = solveℕ!

  q-left : (q u t : ℕ) → (q + u) + t ≡ (q + t) + u
  q-left q u t = solveℕ!

  p-right : (p r t : ℕ) → p + (r + suc t) ≡ (p + r) + suc t
  p-right p r t = solveℕ!

  q-right : (q u t : ℕ) → (q + u) + t ≡ q + (u + t)
  q-right q u t = solveℕ!

  total-shape : (p q t : ℕ) → (p + suc t) + q ≡ suc (p + (q + t))
  total-shape p q t = solveℕ!

module On (Index : Type) (weight : Index → ℕ) (t : ℕ) where
  module T = Terms.On Index weight

  Graded : T.Term → Type
  Graded T.one = Unit
  Graded (T.X false a) = Unit
  Graded (T.X true a) = weight a ≡ t
  Graded (T.Y a) = Unit
  Graded (u T.⊗ v) = Graded u × Graded v

  Up : T.Term → T.Term → Type
  Up u v = (T.p v ≡ T.p u + suc t) × (T.q v + t ≡ T.q u)

  up-prop : (u v : T.Term) → isProp (Up u v)
  up-prop u v = isProp× (isSetℕ _ _) (isSetℕ _ _)

  lift-left : (u v z : T.Term) → Up u z → Up (u T.⊗ v) (z T.⊗ v)
  lift-left u v z up =
    (cong (_+ T.p v) (fst up) ∙ p-left (T.p u) (T.p v) t)
    , (q-left (T.q z) (T.q v) t ∙ cong (_+ T.q v) (snd up))

  lift-right : (u v z : T.Term) → Up v z → Up (u T.⊗ v) (u T.⊗ z)
  lift-right u v z up =
    (cong (T.p u +_) (fst up) ∙ p-right (T.p u) (T.p v) t)
    , (q-right (T.q u) (T.q z) t ∙ cong (T.q u +_) (snd up))

  d-grade : (u : T.Term) → Graded u → All (Up u) (T.d u)
  d-grade T.one valid = tt
  d-grade (T.X false a) valid = tt
  d-grade (T.X true a) valid = (cong suc valid , sym valid) , tt
  d-grade (T.Y a) valid = tt
  d-grade (u T.⊗ v) valid = all-append
    (map (λ z → z T.⊗ v) (T.d u)) (map (u T.⊗_) (T.d v))
    (all-map (λ z → z T.⊗ v) (lift-left u v) (T.d u) (d-grade u (fst valid)))
    (all-map (u T.⊗_) (lift-right u v) (T.d v) (d-grade v (snd valid)))

  up-total : (u v : T.Term) → Up u v
    → T.p v + T.q v ≡ suc (T.p u + T.q u)
  up-total u v up = cong (_+ T.q v) (fst up)
    ∙ total-shape (T.p u) (T.q v) t
    ∙ cong (λ q → suc (T.p u + q)) (snd up)

  output-bound : (cap : ℕ) (u v : T.Term)
    → suc (T.p u + T.q u) ≤ cap → Up u v → T.p v + T.q v ≤ cap
  output-bound cap u v bound up = subst (_≤ cap) (sym (up-total u v up)) bound

  d-bound : (cap : ℕ) (u : T.Term) → Graded u
    → suc (T.p u + T.q u) ≤ cap → All (λ v → T.p v + T.q v ≤ cap) (T.d u)
  d-bound cap u valid bound = all-weaken (λ v → output-bound cap u v bound)
    (T.d u) (d-grade u valid)
