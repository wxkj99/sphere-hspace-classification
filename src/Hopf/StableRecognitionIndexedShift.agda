{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShift where

-- Simultaneously translate stage and homotopy index by one.  The
-- connecting target uses its actual successor normalization; no
-- rewrite is added to Agda's conversion relation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap)
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences
import Hopf.StableRecognitionIndexedInitialShift as Initial
import Hopf.StableRecognitionNatLinearCoordinates as NatCoordinates

module IndexedExactness {ℓ : Level} {R : Ring ℓ}
  (A : ℕ → LeftModule R ℓ) (g : (a : ℕ) → LeftModuleHom (A (suc a)) (A a))
  {B : LeftModule R ℓ} {a : ℕ} (f : LeftModuleHom B (A (suc a))) (exact : ExactAt f (g a)) where
  private
    module Natural = Reindex (λ a → A (suc a)) A g

  transported : {b : ℕ} (p : a ≡ b)
    → ExactAt (compLeftModuleHom f (LinearIso.forward (path-iso (cong (λ a → A (suc a)) p)))) (g b)
  transported {b} p .ExactAt.zero x = Natural.forward-natural p (fst f x)
    ∙ cong (fst (LinearIso.forward (path-iso (cong A p)))) (ExactAt.zero exact x)
    ∙ IsLeftModuleHom.pres0 (snd (LinearIso.forward (path-iso (cong A p))))
  transported {b} p .ExactAt.preimage y zero-y = PT.map
    (λ { (x , px) → x , cong (fst (LinearIso.forward domain)) px ∙ LinearIso.section domain y })
    (ExactAt.preimage exact (fst (LinearIso.backward domain) y)
      (Natural.backward-natural p y ∙ cong (fst (LinearIso.backward codomain)) zero-y
        ∙ IsLeftModuleHom.pres0 (snd (LinearIso.backward codomain))))
    where
    domain = path-iso (cong (λ a → A (suc a)) p)
    codomain = path-iso (cong A p)

module At {ℓ : Level} {R : Ring ℓ} {s : ℕ} (C : IndexedCouple R s) where
  private
    module C = IndexedCouple C

  target-coordinate : (a k : ℕ) → LinearIso (C.D (suc (s + suc a)) (suc k))
    (C.D (suc (suc (s + a))) (suc k))
  target-coordinate a k = path-iso (cong (λ a → C.D (suc a) (suc k)) (+-suc s a))

  shifted : IndexedCouple R s
  shifted .IndexedCouple.D a k = C.D (suc a) (suc k)
  shifted .IndexedCouple.E a k = C.E (suc a) (suc k)
  shifted .IndexedCouple.i a k = C.i (suc a) (suc k)
  shifted .IndexedCouple.j a k = C.j (suc a) (suc k)
  shifted .IndexedCouple.k a k = compLeftModuleHom (C.k (suc a) (suc k))
    (LinearIso.forward (target-coordinate a k))
  shifted .IndexedCouple.i-j a k = C.i-j (suc a) (suc k)
  shifted .IndexedCouple.j-k a k = Change.target (C.j (suc a) (suc k)) (C.k (suc a) (suc k))
    (C.j-k (suc a) (suc k)) (target-coordinate a k)
  shifted .IndexedCouple.k-i a k = IndexedExactness.transported
    (λ a → C.D a (suc k)) (λ a → C.i a (suc k))
    (C.k (suc a) (suc k)) (C.k-i (suc a) (suc k)) (+-suc s a)

shift : ∀ {ℓ} {R : Ring ℓ} {s} → IndexedCouple R s → IndexedCouple R s
shift = At.shifted

module OnMap {ℓ : Level} {R : Ring ℓ} {s : ℕ} {C T : IndexedCouple R s} (f : IndexedMap C T) where
  private
    module C = IndexedCouple C
    module T = IndexedCouple T
    module Natural (k : ℕ) = Reindex (λ a → C.D a (suc k))
      (λ a → T.D a (suc k)) (λ a → IndexedMap.D-map f a (suc k))

  shifted-map : IndexedMap (shift C) (shift T)
  shifted-map .IndexedMap.D-map a k = IndexedMap.D-map f (suc a) (suc k)
  shifted-map .IndexedMap.E-map a k = IndexedMap.E-map f (suc a) (suc k)
  shifted-map .IndexedMap.i-square a k = IndexedMap.i-square f (suc a) (suc k)
  shifted-map .IndexedMap.j-square a k = IndexedMap.j-square f (suc a) (suc k)
  shifted-map .IndexedMap.k-square a k x =
    Natural.forward-natural k (cong suc (+-suc s a)) (fst (C.k (suc a) (suc k)) x)
    ∙ cong (fst (LinearIso.forward (At.target-coordinate T a k))) (IndexedMap.k-square f (suc a) (suc k) x)

  shifted-equivalence : Equivalences.IsEquivalence f → Equivalences.IsEquivalence shifted-map
  shifted-equivalence e .Equivalences.IsEquivalence.D a k = Equivalences.IsEquivalence.D e (suc a) (suc k)
  shifted-equivalence e .Equivalences.IsEquivalence.E a k = Equivalences.IsEquivalence.E e (suc a) (suc k)

module InitialComparison {ℓ : Level} {R : Ring ℓ} (C : IndexedCouple R zero) where
  map : IndexedMap (Initial.step C) (shift C)
  map .IndexedMap.D-map a k = idLeftModuleHom _
  map .IndexedMap.E-map a k = idLeftModuleHom _
  map .IndexedMap.i-square a k x = refl
  map .IndexedMap.j-square a k x = refl
  map .IndexedMap.k-square a k x = sym (NatCoordinates.On.forward-refl
    (λ a → IndexedCouple.D C (suc a) (suc k)) (fst (IndexedCouple.k C (suc a) (suc k)) x))

  equivalence : Equivalences.IsEquivalence map
  equivalence .Equivalences.IsEquivalence.D a k = snd (idEquiv _)
  equivalence .Equivalences.IsEquivalence.E a k = snd (idEquiv _)
