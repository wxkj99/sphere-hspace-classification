{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedCoupleEquivalence where

-- Actual isomorphisms survive both constructions in the derived
-- couple: the D image and the E kernel/image quotient.  The resulting
-- equivalence has the existing iterate-map as its forward map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionIndexedCouple
open import Hopf.StableRecognitionIndexedCoupleMap
open import Hopf.StableRecognitionFiniteComparison using (equiv-injective)
import Hopf.StableRecognitionFiniteComparison as Comparison
import Hopf.StableRecognitionExactCoupleImageMap as ImageMap

module ImageEquivalence {ℓ : Level} {R : Ring ℓ} {A B A' B' : LeftModule R ℓ}
  (f : LeftModuleHom A B) (g : LeftModuleHom A' B')
  (source : LeftModuleHom A A') (target : LeftModuleHom B B')
  (square : ∀ x → fst target (fst f x) ≡ fst g (fst source x))
  (source-equivalence : isEquiv (fst source)) (target-equivalence : isEquiv (fst target)) where
  private
    module I = ImageMap.OnSquare f g source target square

  onto : isSurjection (fst I.map)
  onto = I.T.elimProp (λ _ → PT.isPropPropTrunc) λ y → PT.map
    (λ { (x , p) → fst I.S.factor x , I.on-image x ∙ cong (fst I.T.factor) p })
    (isEquiv→isSurjection source-equivalence y)

  equivalence : isEquiv (fst I.map)
  equivalence = isEmbedding×isSurjection→isEquiv
    (injEmbedding I.T.is-set
      (λ {x} {y} p → I.S.path (equiv-injective target-equivalence (fst x) (fst y) (cong fst p)))
    , onto)

record IsEquivalence {ℓ : Level} {R : Ring ℓ} {s : ℕ} {C T : IndexedCouple R s}
  (f : IndexedMap C T) : Type ℓ where
  field
    D : (a k : ℕ) → isEquiv (fst (IndexedMap.D-map f a k))
    E : (a k : ℕ) → isEquiv (fst (IndexedMap.E-map f a k))

derive-equivalence : ∀ {ℓ} {R : Ring ℓ} {s} {C T : IndexedCouple R s}
  (f : IndexedMap C T) → IsEquivalence f → IsEquivalence (derive-map f)
derive-equivalence {s = s} {C} {T} f e .IsEquivalence.D a k =
  ImageEquivalence.equivalence (IndexedCouple.i C (s + a) (suc k))
    (IndexedCouple.i T (s + a) (suc k))
    (IndexedMap.D-map f (suc (s + a)) (suc k)) (IndexedMap.D-map f (s + a) (suc k))
    (IndexedMap.i-square f (s + a) (suc k))
    (IsEquivalence.D e (suc (s + a)) (suc k)) (IsEquivalence.D e (s + a) (suc k))
derive-equivalence {s = s} f e .IsEquivalence.E a k = snd (fst
  (Comparison.WindowComparison.homology-equivalence (OnMap.Next.window-map f a k)
    (IsEquivalence.E e (suc (s + a)) (suc k))
    (isEquiv→isSurjection (IsEquivalence.E e a (suc (suc k))))
    (equiv-injective (IsEquivalence.E e (suc (s + suc (s + a))) k))))

iterate-equivalence : ∀ {ℓ} {R : Ring ℓ} {C T : IndexedCouple R zero}
  (s : ℕ) (f : IndexedMap C T) → IsEquivalence f → IsEquivalence (iterate-map s f)
iterate-equivalence zero f e = e
iterate-equivalence (suc s) f e = derive-equivalence (iterate-map s f) (iterate-equivalence s f e)

module Pages {ℓ : Level} {R : Ring ℓ} {C T : IndexedCouple R zero}
  (f : IndexedMap C T) (e : IsEquivalence f) where
  D : (s a k : ℕ) → LeftModuleEquiv (IndexedCouple.D (iterate s C) a k)
    (IndexedCouple.D (iterate s T) a k)
  fst (D s a k) = fst (IndexedMap.D-map (iterate-map s f) a k)
    , IsEquivalence.D (iterate-equivalence s f e) a k
  snd (D s a k) = snd (IndexedMap.D-map (iterate-map s f) a k)

  E : (s a k : ℕ) → LeftModuleEquiv (IndexedCouple.E (iterate s C) a k)
    (IndexedCouple.E (iterate s T) a k)
  fst (E s a k) = fst (IndexedMap.E-map (iterate-map s f) a k)
    , IsEquivalence.E (iterate-equivalence s f e) a k
  snd (E s a k) = snd (IndexedMap.E-map (iterate-map s f) a k)
