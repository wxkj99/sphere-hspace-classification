{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelTensorCoordinates where

-- Actual initial tensor basis coordinates, with both bidegrees retained.
-- Each factor has exactly one arbitrary Y exponent and one X bit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; isSetℕ; snotz)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.Empty as Empty
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
import Hopf.StableRecognitionBorelBottom as Bottom
import Hopf.StableRecognitionBorelCountdown as Pages
import Hopf.StableRecognitionBorelGrading as Grading
import Hopf.StableRecognitionBorelGradedWindow as Graded

choose : Bool → ℕ → ℕ
choose false w = 0
choose true w = w

factor : ℕ → Bool → Basis
factor j false = power j
factor j true = mixed j

exponent-of : Basis → ℕ
exponent-of (power j) = j
exponent-of (mixed j) = j

choice-of : Basis → Bool
choice-of (power j) = false
choice-of (mixed j) = true

module Family (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N) (offset : X → ℕ) where
  module B = Bottom.Family X N enumeration offset
  private module G = Grading.At 1

  exponents : ∀ k name → B.Tuple k name → Fin.Fin k → ℕ
  exponents zero name x ()
  exponents (suc k) name (a , x) (inl tt) = exponent-of a
  exponents (suc k) name (a , x) (inr i) = exponents k (λ i → name (inr i)) x i

  choices : ∀ k name → B.Tuple k name → Fin.Fin k → Bool
  choices zero name x ()
  choices (suc k) name (a , x) (inl tt) = choice-of a
  choices (suc k) name (a , x) (inr i) = choices k (λ i → name (inr i)) x i

  assemble : ∀ k name → (Fin.Fin k → ℕ) → (Fin.Fin k → Bool) → B.Tuple k name
  assemble zero name e c = tt
  assemble (suc k) name e c = factor (e (inl tt)) (c (inl tt)) ,
    assemble k (λ i → name (inr i)) (λ i → e (inr i)) (λ i → c (inr i))

  private
    exponents-assemble : ∀ k name e c → exponents k name (assemble k name e c) ≡ e
    exponents-assemble zero name e c = funExt λ ()
    exponents-assemble (suc k) name e c = funExt λ
      { (inl tt) → head
      ; (inr i) → funExt⁻ (exponents-assemble k (λ j → name (inr j)) (λ j → e (inr j)) (λ j → c (inr j))) i }
      where
      head : exponents (suc k) name (assemble (suc k) name e c) (inl tt) ≡ e (inl tt)
      head with c (inl tt)
      ... | false = refl
      ... | true = refl

    choices-assemble : ∀ k name e c → choices k name (assemble k name e c) ≡ c
    choices-assemble zero name e c = funExt λ ()
    choices-assemble (suc k) name e c = funExt λ
      { (inl tt) → head
      ; (inr i) → funExt⁻ (choices-assemble k (λ j → name (inr j)) (λ j → e (inr j)) (λ j → c (inr j))) i }
      where
      head : choices (suc k) name (assemble (suc k) name e c) (inl tt) ≡ c (inl tt)
      head with c (inl tt)
      ... | false = refl
      ... | true = refl

    assemble-extract : ∀ k name x → assemble k name (exponents k name x) (choices k name x) ≡ x
    assemble-extract zero name x = refl
    assemble-extract (suc k) name (power j , x) = cong (power j ,_) (assemble-extract k (λ i → name (inr i)) x)
    assemble-extract (suc k) name (mixed j , x) = cong (mixed j ,_) (assemble-extract k (λ i → name (inr i)) x)

  Coordinates : Type
  Coordinates = (X → ℕ) × (X → Bool)

  to-coordinates : B.Tuple N B.name → Coordinates
  to-coordinates x = (λ a → exponents N B.name x (fst enumeration a)) ,
    (λ a → choices N B.name x (fst enumeration a))

  from-coordinates : Coordinates → B.Tuple N B.name
  from-coordinates (e , c) = assemble N B.name (λ i → e (B.name i)) (λ i → c (B.name i))

  to-from : ∀ v → to-coordinates (from-coordinates v) ≡ v
  to-from (e , c) = cong₂ _,_
    (funExt λ a → funExt⁻ (exponents-assemble N B.name (λ i → e (B.name i)) (λ i → c (B.name i))) (fst enumeration a)
      ∙ cong e (retEq enumeration a))
    (funExt λ a → funExt⁻ (choices-assemble N B.name (λ i → e (B.name i)) (λ i → c (B.name i))) (fst enumeration a)
      ∙ cong c (retEq enumeration a))

  from-to : ∀ x → from-coordinates (to-coordinates x) ≡ x
  from-to x = cong₂ (assemble N B.name)
    (funExt λ i → cong (exponents N B.name x) (secEq enumeration i))
    (funExt λ i → cong (choices N B.name x) (secEq enumeration i))
    ∙ assemble-extract N B.name x

  tensor-iso : Iso (B.Tuple N B.name) Coordinates
  Iso.fun tensor-iso = to-coordinates
  Iso.inv tensor-iso = from-coordinates
  Iso.sec tensor-iso = to-from
  Iso.ret tensor-iso = from-to

  choice-degree : (X → Bool) → ℕ
  choice-degree c = Fin.totalSum (λ i → choose (c (B.name i)) (suc (offset (B.name i))))

  private
    initial-weight : ∀ e → G.weight (Pages.label 1 e) ≡ suc e
    initial-weight zero = refl
    initial-weight (suc e) = refl

    factor-horizontal : ∀ e j b → G.factor-p (G.weight (Pages.label 1 e)) (factor j b) ≡ j · suc (suc e)
    factor-horizontal e j false = cong (j ·_) (cong suc (initial-weight e))
    factor-horizontal e j true = cong (j ·_) (cong suc (initial-weight e))

    factor-vertical : ∀ e j b → G.factor-q (G.weight (Pages.label 1 e)) (factor j b) ≡ choose b (suc e)
    factor-vertical e j false = refl
    factor-vertical e j true = initial-weight e

    horizontal-assemble : ∀ k name e c → B.horizontal k name (assemble k name e c)
      ≡ Fin.totalSum (λ i → e i · suc (suc (offset (name i))))
    horizontal-assemble zero name e c = refl
    horizontal-assemble (suc k) name e c = cong₂ _+_
      (factor-horizontal (offset (name (inl tt))) (e (inl tt)) (c (inl tt)))
      (horizontal-assemble k (λ i → name (inr i)) (λ i → e (inr i)) (λ i → c (inr i)))

    vertical-assemble : ∀ k name e c → B.vertical k name (assemble k name e c)
      ≡ Fin.totalSum (λ i → choose (c i) (suc (offset (name i))))
    vertical-assemble zero name e c = refl
    vertical-assemble (suc k) name e c = cong₂ _+_
      (factor-vertical (offset (name (inl tt))) (e (inl tt)) (c (inl tt)))
      (vertical-assemble k (λ i → name (inr i)) (λ i → e (inr i)) (λ i → c (inr i)))

  horizontal-from : ∀ v → B.horizontal N B.name (from-coordinates v) ≡ B.exponent-degree (fst v)
  horizontal-from (e , c) = horizontal-assemble N B.name (λ i → e (B.name i)) (λ i → c (B.name i))

  vertical-from : ∀ v → B.vertical N B.name (from-coordinates v) ≡ choice-degree (snd v)
  vertical-from (e , c) = vertical-assemble N B.name (λ i → e (B.name i)) (λ i → c (B.name i))

  horizontal-to : ∀ x → B.horizontal N B.name x ≡ B.exponent-degree (fst (to-coordinates x))
  horizontal-to x = sym (cong (B.horizontal N B.name) (from-to x)) ∙ horizontal-from (to-coordinates x)

  vertical-to : ∀ x → B.vertical N B.name x ≡ choice-degree (snd (to-coordinates x))
  vertical-to x = sym (cong (B.vertical N B.name) (from-to x)) ∙ vertical-from (to-coordinates x)

  HomogeneousChoices : ℕ → Type
  HomogeneousChoices q = Σ[ c ∈ (X → Bool) ] (choice-degree c ≡ q)

  homogeneous-iso : ∀ p q → Iso (Graded.At.C.Basis 1 (Pages.labels 1 B.pool) p q)
    (B.HomogeneousExponents p × HomogeneousChoices q)
  Iso.fun (homogeneous-iso p q) (x , hp , hq) =
    (fst (to-coordinates x) , sym (horizontal-to x) ∙ hp) ,
    (snd (to-coordinates x) , sym (vertical-to x) ∙ hq)
  Iso.inv (homogeneous-iso p q) ((e , hp) , (c , hq)) =
    from-coordinates (e , c) , (horizontal-from (e , c) ∙ hp) , (vertical-from (e , c) ∙ hq)
  Iso.sec (homogeneous-iso p q) ((e , hp) , (c , hq)) = cong₂ _,_
    (Σ≡Prop (λ _ → isSetℕ _ _) (cong fst (to-from (e , c))))
    (Σ≡Prop (λ _ → isSetℕ _ _) (cong snd (to-from (e , c))))
  Iso.ret (homogeneous-iso p q) (x , hp , hq) =
    Σ≡Prop (λ _ → isProp× (isSetℕ _ _) (isSetℕ _ _)) (from-to x)

  private
    positive-head : ∀ e a → G.weight (Pages.label 1 e) + a ≡ zero → Empty.⊥
    positive-head zero a h = snotz h
    positive-head (suc e) a h = snotz h

    exponents-zero : ∀ k name (x : B.Tuple k name) (closed : B.vertical k name x ≡ zero)
      → exponents k name x ≡ B.extract k name x closed
    exponents-zero zero name x closed = funExt λ ()
    exponents-zero (suc k) name (power j , x) closed = funExt λ
      { (inl tt) → refl
      ; (inr i) → funExt⁻ (exponents-zero k (λ a → name (inr a)) x closed) i }
    exponents-zero (suc k) name (mixed j , x) closed = Empty.rec
      (positive-head (offset (name (inl tt))) (B.vertical k (λ a → name (inr a)) x) closed)

  -- In vertical degree zero the tensor split keeps the actual bottom
  -- basis element unchanged, including all its arbitrary Y exponents.
  zero-base-exponents : (p : ℕ) (v : Graded.At.C.Basis 1 (Pages.labels 1 B.pool) p 0)
    → fst (Iso.fun (homogeneous-iso p 0) v) ≡ Iso.fun (B.bottom-exponent-iso p) v
  zero-base-exponents p (x , hp , hq) = Σ≡Prop (λ _ → isSetℕ _ _)
    (funExt λ a → funExt⁻ (exponents-zero N B.name x hq) (fst enumeration a))
