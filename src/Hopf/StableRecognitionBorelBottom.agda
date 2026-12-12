{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelBottom where

-- The actual q=0 part of the initial tensor basis is precisely the
-- polynomial exponent basis.  Positivity of the initial X weights
-- excludes mixed factors; no cohomology generation claim is involved.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; isSetℕ; snotz)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.Empty as Empty
open import Cubical.Data.List.Base using ([]; _∷_)
open import Hopf.StableRecognitionBorelFactor using (power; mixed)
open import Hopf.StableRecognitionBorelFinite using (Input)
open import Hopf.StableRecognitionBorelGrading using (marks)
import Hopf.StableRecognitionBorelGrading as Grading
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelCountdown as Pages

module Family (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N) (offset : X → ℕ) where
  private module G = Grading.At 1

  pool-for : (k : ℕ) → (Fin.Fin k → X) → Pages.Pool
  pool-for zero name = []
  pool-for (suc k) name = offset (name (inl tt)) ∷ pool-for k (λ i → name (inr i))

  name : Fin.Fin N → X
  name = invEq enumeration

  pool : Pages.Pool
  pool = pool-for N name

  Tuple : (k : ℕ) → (Fin.Fin k → X) → Type
  Tuple k name = Input (marks (Pages.labels 1 (pool-for k name)))

  horizontal : ∀ k name → Tuple k name → ℕ
  horizontal k name = G.p (Pages.labels 1 (pool-for k name))

  vertical : ∀ k name → Tuple k name → ℕ
  vertical k name = G.q (Pages.labels 1 (pool-for k name))

  private
    positive-head : ∀ e a → G.weight (Pages.label 1 e) + a ≡ zero → Empty.⊥
    positive-head zero a h = snotz h
    positive-head (suc e) a h = snotz h

    initial-weight : ∀ e → G.weight (Pages.label 1 e) ≡ suc e
    initial-weight zero = refl
    initial-weight (suc e) = refl

  extract : ∀ k name → (x : Tuple k name) → vertical k name x ≡ zero → Fin.Fin k → ℕ
  extract zero name x closed ()
  extract (suc k) name (power j , x) closed (inl tt) = j
  extract (suc k) name (power j , x) closed (inr i) = extract k (λ i → name (inr i)) x closed i
  extract (suc k) name (mixed j , x) closed i = Empty.rec
    (positive-head (offset (name (inl tt))) (vertical k (λ i → name (inr i)) x) closed)

  pure-tuple : ∀ k name → (Fin.Fin k → ℕ) → Tuple k name
  pure-tuple zero name e = tt
  pure-tuple (suc k) name e = power (e (inl tt)) , pure-tuple k (λ i → name (inr i)) (λ i → e (inr i))

  pure-vertical : ∀ k name e → vertical k name (pure-tuple k name e) ≡ zero
  pure-vertical zero name e = refl
  pure-vertical (suc k) name e = pure-vertical k (λ i → name (inr i)) (λ i → e (inr i))

  private
    extract-pure : ∀ k name e closed → extract k name (pure-tuple k name e) closed ≡ e
    extract-pure zero name e closed = funExt λ ()
    extract-pure (suc k) name e closed = funExt λ
      { (inl tt) → refl
      ; (inr i) → funExt⁻ (extract-pure k (λ j → name (inr j)) (λ j → e (inr j)) closed) i }

    pure-extract : ∀ k name x closed → pure-tuple k name (extract k name x closed) ≡ x
    pure-extract zero name x closed = refl
    pure-extract (suc k) name (power j , x) closed =
      cong (power j ,_) (pure-extract k (λ i → name (inr i)) x closed)
    pure-extract (suc k) name (mixed j , x) closed = Empty.rec
      (positive-head (offset (name (inl tt))) (vertical k (λ i → name (inr i)) x) closed)

  Pure : Type
  Pure = Σ[ x ∈ Tuple N name ] (vertical N name x ≡ zero)

  Exponents : Type
  Exponents = X → ℕ

  to-exponents : Pure → Exponents
  to-exponents (x , closed) a = extract N name x closed (fst enumeration a)

  from-exponents : Exponents → Pure
  from-exponents e = pure-tuple N name (λ i → e (name i)) , pure-vertical N name (λ i → e (name i))

  to-from : ∀ e → to-exponents (from-exponents e) ≡ e
  to-from e = funExt λ a → funExt⁻
    (extract-pure N name (λ i → e (name i)) (pure-vertical N name (λ i → e (name i)))) (fst enumeration a)
      ∙ cong e (retEq enumeration a)

  from-to : ∀ v → from-exponents (to-exponents v) ≡ v
  from-to (x , closed) = Σ≡Prop (λ _ → isSetℕ _ _)
    (cong (pure-tuple N name) (funExt λ i → cong (extract N name x closed) (secEq enumeration i))
      ∙ pure-extract N name x closed)

  pure-exponent-iso : Iso Pure Exponents
  Iso.fun pure-exponent-iso = to-exponents
  Iso.inv pure-exponent-iso = from-exponents
  Iso.sec pure-exponent-iso = to-from
  Iso.ret pure-exponent-iso = from-to

  exponent-degree : Exponents → ℕ
  exponent-degree e = Fin.totalSum (λ i → e (name i) · suc (suc (offset (name i))))

  private
    horizontal-pure : ∀ k name e → horizontal k name (pure-tuple k name e)
      ≡ Fin.totalSum (λ i → e i · suc (suc (offset (name i))))
    horizontal-pure zero name e = refl
    horizontal-pure (suc k) name e = cong₂ _+_
      (cong (λ w → e (inl tt) · suc w) (initial-weight (offset (name (inl tt)))))
      (horizontal-pure k (λ i → name (inr i)) (λ i → e (inr i)))

  from-degree : ∀ e → horizontal N name (fst (from-exponents e)) ≡ exponent-degree e
  from-degree e = horizontal-pure N name (λ i → e (name i))

  to-degree : ∀ v → horizontal N name (fst v) ≡ exponent-degree (to-exponents v)
  to-degree v = sym (cong (λ x → horizontal N name (fst x)) (from-to v)) ∙ from-degree (to-exponents v)

  HomogeneousExponents : ℕ → Type
  HomogeneousExponents d = Σ[ e ∈ Exponents ] (exponent-degree e ≡ d)

  private
    homogeneous-iso : ∀ d → Iso (Σ[ v ∈ Pure ] (horizontal N name (fst v) ≡ d)) (HomogeneousExponents d)
    Iso.fun (homogeneous-iso d) (v , grade) = to-exponents v , sym (to-degree v) ∙ grade
    Iso.inv (homogeneous-iso d) (e , grade) = from-exponents e , from-degree e ∙ grade
    Iso.sec (homogeneous-iso d) (e , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (to-from e)
    Iso.ret (homogeneous-iso d) (v , grade) = Σ≡Prop (λ _ → isSetℕ _ _) (from-to v)

    central-pure-iso : ∀ d → Iso (Graded.At.C.Basis 1 (Pages.labels 1 pool) d 0)
      (Σ[ v ∈ Pure ] (horizontal N name (fst v) ≡ d))
    Iso.fun (central-pure-iso d) (x , hp , hq) = (x , hq) , hp
    Iso.inv (central-pure-iso d) ((x , hq) , hp) = x , hp , hq
    Iso.sec (central-pure-iso d) _ = refl
    Iso.ret (central-pure-iso d) _ = refl

  bottom-exponent-iso : ∀ d → Iso (Graded.At.C.Basis 1 (Pages.labels 1 pool) d 0) (HomogeneousExponents d)
  bottom-exponent-iso d = compIso (central-pure-iso d) (homogeneous-iso d)
