{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethCupEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.BoundedKunnethEvaluation using (K; MapK; fund; cupWith)
import Hopf.BoundedKunnethEvaluationLinear as Linear
import Hopf.BoundedKunnethCoordinates as RawSum
open import Hopf.BoundedKunnethExternal using (sumH)

private
  cast-zero : ∀ {m n} (p : m ≡ n) → subst (EM ℤ/2) p (0ₖ m) ≡ 0ₖ n
  cast-zero p = fromPathP λ i → 0ₖ (p i)

term : (B : Pointed₀) (left right N : ℕ) → left +' right ≡ N
  → B →∙ K right → K left →∙ MapK B N
term B left right N grade β .fst x .fst b = subst (EM ℤ/2) grade
  (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = left} {m = right} x (β .fst b))
term B left right N grade β .fst x .snd = cong (subst (EM ℤ/2) grade)
  (cong (Cup._⌣ₖ_ {G'' = ℤ/2Ring} {n = left} {m = right} x) (β .snd)
    ∙ Cup.⌣ₖ-0ₖ {G'' = ℤ/2Ring} left right x) ∙ cast-zero grade
term B left right N grade β .snd = →∙Homogeneous≡ (isHomogeneousEM N) (funExt λ b →
  cong (subst (EM ℤ/2) grade)
    (Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} left right (β .fst b)) ∙ cast-zero grade)

opaque
  term-refl : (B : Pointed₀) (k q : ℕ) (β : B →∙ K q)
    → term B k q (k +' q) refl β ≡ cupWith B k q β
  term-refl B k q β = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM (k +' q)))
    (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM (k +' q))
      (funExt λ b → transportRefl _))

  post-zero : (A B : Pointed₀) (k N : ℕ) (f : A →∙ MapK B N)
    → ST.map (f ∘∙_) (1π' k) ≡ 1π' k
  post-zero A B k N f = cong ST.∣_∣₂
    (→∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousEM N)) (funExt λ _ → f .snd))

-- This packages the same normalized sphere evaluation after any total
-- degree equality. Its finite-sum formula refers to the actual EM sum.
record Data (B : Pointed₀) (k q N : ℕ) (degree : k +' q ≡ N) : Type where
  field
    evaluate : π' k (MapK B N) → E.coHom q ℤ/2 (typ B)
    equivalent : isEquiv evaluate
    at-zero : evaluate (1π' k) ≡ E.0ₕ q
    at-generator : (β : B →∙ K q)
      → evaluate ST.∣ term B k q N degree β ∘∙ fund k ∣₂ ≡ ST.∣ β .fst ∣₂
    at-sum : (count : ℕ) (f : S₊∙ k →∙ MapK B N)
      (terms : Fin count → S₊∙ k →∙ MapK B N)
      → ((z : typ (S₊∙ k)) (b : typ B)
        → f .fst z .fst b ≡ RawSum.sum N count (λ i → terms i .fst z .fst b))
      → evaluate ST.∣ f ∣₂ ≡ sumH q count (λ i → evaluate ST.∣ terms i ∣₂)

evaluation : (B : Pointed₀) (k q : ℕ) → 1 ≤ q
  → (N : ℕ) (degree : k +' q ≡ N) → Data B k q N degree
evaluation B k q positive N degree = J (λ N degree → Data B k q N degree) initial degree
  where
  module L = Linear.At B k q
  initial : Data B k q (k +' q) refl
  Data.evaluate initial = L.coordinateH
  Data.equivalent initial = L.coordinateH-equivalent positive
  Data.at-zero initial = L.coordinateH-zero
  Data.at-generator initial β = cong L.coordinateH
    (cong ST.∣_∣₂ (cong (_∘∙ fund k) (term-refl B k q β))) ∙ L.coordinateH-generator β
  Data.at-sum initial = L.actual-sum
