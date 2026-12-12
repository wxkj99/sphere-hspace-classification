{-# OPTIONS --safe #-}
module Hopf.StableRecognitionIndexedMapComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (suc; _+_)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap)
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences

identity : ∀ {ℓ} {R : Ring ℓ} {s} (C : IndexedCouple R s) → IndexedMap C C
identity C .IndexedMap.D-map a k = idLeftModuleHom _
identity C .IndexedMap.E-map a k = idLeftModuleHom _
identity C .IndexedMap.i-square a k x = refl
identity C .IndexedMap.j-square a k x = refl
identity C .IndexedMap.k-square a k x = refl

identity-equivalence : ∀ {ℓ} {R : Ring ℓ} {s} (C : IndexedCouple R s)
  → Equivalences.IsEquivalence (identity C)
identity-equivalence C .Equivalences.IsEquivalence.D a k = snd (idEquiv _)
identity-equivalence C .Equivalences.IsEquivalence.E a k = snd (idEquiv _)

compose : ∀ {ℓ} {R : Ring ℓ} {s} {A B C : IndexedCouple R s}
  → IndexedMap A B → IndexedMap B C → IndexedMap A C
compose f g .IndexedMap.D-map a k = compLeftModuleHom (IndexedMap.D-map f a k) (IndexedMap.D-map g a k)
compose f g .IndexedMap.E-map a k = compLeftModuleHom (IndexedMap.E-map f a k) (IndexedMap.E-map g a k)
compose f g .IndexedMap.i-square a k x = cong (fst (IndexedMap.D-map g a k)) (IndexedMap.i-square f a k x)
  ∙ IndexedMap.i-square g a k (fst (IndexedMap.D-map f (suc a) k) x)
compose f g .IndexedMap.j-square a k x = cong (fst (IndexedMap.E-map g a k)) (IndexedMap.j-square f a k x)
  ∙ IndexedMap.j-square g a k (fst (IndexedMap.D-map f a (suc k)) x)
compose {s = s} f g .IndexedMap.k-square a k x =
  cong (fst (IndexedMap.D-map g (suc (s + a)) k)) (IndexedMap.k-square f a k x)
  ∙ IndexedMap.k-square g a k (fst (IndexedMap.E-map f a k) x)

equivalence : ∀ {ℓ} {R : Ring ℓ} {s} {A B C : IndexedCouple R s}
  (f : IndexedMap A B) (g : IndexedMap B C)
  → Equivalences.IsEquivalence f → Equivalences.IsEquivalence g
  → Equivalences.IsEquivalence (compose f g)
equivalence f g ef eg .Equivalences.IsEquivalence.D a k = snd (compEquiv
  (fst (IndexedMap.D-map f a k) , Equivalences.IsEquivalence.D ef a k)
  (fst (IndexedMap.D-map g a k) , Equivalences.IsEquivalence.D eg a k))
equivalence f g ef eg .Equivalences.IsEquivalence.E a k = snd (compEquiv
  (fst (IndexedMap.E-map f a k) , Equivalences.IsEquivalence.E ef a k)
  (fst (IndexedMap.E-map g a k) , Equivalences.IsEquivalence.E eg a k))
