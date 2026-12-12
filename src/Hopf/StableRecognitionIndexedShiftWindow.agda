{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShiftWindow where

-- Local image/window coordinates for commuting a fixed index shift
-- with one actual derivation.  All maps are specified path-coordinate
-- maps and the actual induced image and homology maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Functions.Surjection using (isEquiv→isSurjection)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedShift as Shift
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences
import Hopf.StableRecognitionExactCoupleImageMap as ImageMap
import Hopf.StableRecognitionDerivedWindowMap as LocalMap
import Hopf.StableRecognitionFiniteComparison as Comparison
import Hopf.StableRecognitionNatLinearCoordinates as Nat

module At {ℓ : Level} {R : Ring ℓ} {s : ℕ} (C : IndexedCouple R s) where
  module C = IndexedCouple C
  module S = Indexed.At (Shift.shift C)
  module T = Indexed.At C

  t n : ℕ → ℕ
  t a = suc (s + a)
  n a = t (t a)

  pD : (a : ℕ) → suc (s + a) ≡ s + suc a
  pD a = sym (+-suc s a)

  pV : (a : ℕ) → suc (t a) ≡ t (suc a)
  pV a = cong suc (pD a)

  pW : (a : ℕ) → suc (n a) ≡ n (suc a)
  pW a = sym (cong suc (+-suc s (t a))) ∙ cong t (pV a)

  module D (k : ℕ) = Nat.On (λ a → C.D a k)
  module E (k : ℕ) = Nat.On (λ a → C.E a k)
  module I (k : ℕ) = Reindex (λ a → C.D (suc a) k) (λ a → C.D a k) (λ a → C.i a k)
  module J (k : ℕ) = Reindex (λ a → C.D a (suc k)) (λ a → C.E a k) (λ a → C.j a k)
  module K (k : ℕ) = Reindex (λ a → C.E a k) (λ a → C.D (t a) k) (λ a → C.k a k)
  module ImageNatural (k : ℕ) = Reindex (λ a → T.Im.image-module a k)
    (λ a → C.D a k) (λ a → T.Im.inclusion a k)
  module ShiftImageNatural (k : ℕ) = Reindex (λ a → S.Im.image-module a k)
    (λ a → C.D (suc a) (suc k)) (λ a → S.Im.inclusion a k)

  d-domain : (a k : ℕ) → LinearIso (C.D (suc (suc (s + a))) (suc (suc k)))
    (C.D (suc (s + suc a)) (suc (suc k)))
  d-domain a k = path-iso (cong (λ a → C.D a (suc (suc k))) (pV a))

  d-codomain : (a k : ℕ) → LinearIso (C.D (suc (s + a)) (suc (suc k)))
    (C.D (s + suc a) (suc (suc k)))
  d-codomain a k = path-iso (cong (λ a → C.D a (suc (suc k))) (pD a))

  d-square : (a k : ℕ) (x : fst (C.D (suc (suc (s + a))) (suc (suc k))))
    → fst (LinearIso.forward (d-codomain a k)) (fst (C.i (suc (s + a)) (suc (suc k))) x)
      ≡ fst (C.i (s + suc a) (suc (suc k))) (fst (LinearIso.forward (d-domain a k)) x)
  d-square a k x = sym (I.forward-natural (suc (suc k)) (pD a) x)

  module DImage (a k : ℕ) = ImageMap.OnSquare
    (IndexedCouple.i (Shift.shift C) (s + a) (suc k)) (C.i (s + suc a) (suc (suc k)))
    (LinearIso.forward (d-domain a k)) (LinearIso.forward (d-codomain a k)) (d-square a k)

  diagram-map : (a k : ℕ) → LocalMap.DiagramMap (S.diagram a k) (T.diagram (suc a) (suc k))
  diagram-map a k .LocalMap.DiagramMap.U-map = idLeftModuleHom _
  diagram-map a k .LocalMap.DiagramMap.V-map = LinearIso.forward
    (path-iso (cong (λ a → C.E a (suc (suc k))) (pV a)))
  diagram-map a k .LocalMap.DiagramMap.W-map = LinearIso.forward
    (path-iso (cong (λ a → C.E a (suc k)) (pW a)))
  diagram-map a k .LocalMap.DiagramMap.DL-map = LinearIso.forward (d-codomain a (suc k))
  diagram-map a k .LocalMap.DiagramMap.D-map = LinearIso.forward (d-domain a (suc k))
  diagram-map a k .LocalMap.DiagramMap.DN-map = LinearIso.forward
    (path-iso (cong (λ a → C.D a (suc (suc k))) (pW a)))
  diagram-map a k .LocalMap.DiagramMap.DF-map = LinearIso.forward
    (path-iso (cong (λ a → C.D a (suc (suc k))) (cong suc (pW a))))
  diagram-map a k .LocalMap.DiagramMap.iL-square = d-square a (suc k)
  diagram-map a k .LocalMap.DiagramMap.iN-square x = sym (I.forward-natural (suc (suc k)) (pW a) x)
  diagram-map a k .LocalMap.DiagramMap.j-square x = sym (J.forward-natural (suc (suc k)) (pV a) x)
  diagram-map a k .LocalMap.DiagramMap.kL-square x = D.round-trip (suc (suc (suc k)))
    (cong suc (+-suc s a)) (pV a) (fst (C.k (suc a) (suc (suc (suc k)))) x)
  diagram-map a k .LocalMap.DiagramMap.k-square x =
    D.composite (suc (suc k)) (cong suc (+-suc s (t a))) (pW a) (cong t (pV a))
      (fst (C.k (suc (t a)) (suc (suc k))) x)
    ∙ sym (K.forward-natural (suc (suc k)) (pV a) x)
  diagram-map a k .LocalMap.DiagramMap.jN-square x = sym (J.forward-natural (suc k) (pW a) x)

  module Next (a k : ℕ) = LocalMap.OnMap (diagram-map a k)

  D-map : (a k : ℕ) → LeftModuleHom (S.D' a k) (T.D' (suc a) (suc k))
  D-map = DImage.map

  E-map : (a k : ℕ) → LeftModuleHom (S.E' a k) (T.E' (suc a) (suc k))
  E-map = Next.E'-map

  D-isEquiv : (a k : ℕ) → isEquiv (fst (D-map a k))
  D-isEquiv a k = Equivalences.ImageEquivalence.equivalence
    (IndexedCouple.i (Shift.shift C) (s + a) (suc k)) (C.i (s + suc a) (suc (suc k)))
    (LinearIso.forward (d-domain a k)) (LinearIso.forward (d-codomain a k)) (d-square a k)
    (snd (fst (linear-equivalence (d-domain a k)))) (snd (fst (linear-equivalence (d-codomain a k))))

  E-isEquiv : (a k : ℕ) → isEquiv (fst (E-map a k))
  E-isEquiv a k = snd (fst (Comparison.WindowComparison.homology-equivalence (Next.window-map a k)
    (snd (fst (linear-equivalence (path-iso (cong (λ a → C.E a (suc (suc k))) (pV a))))))
    (isEquiv→isSurjection (snd (idEquiv _)))
    (Comparison.equiv-injective (snd (fst (linear-equivalence
      (path-iso (cong (λ a → C.E a (suc k)) (pW a)))))))))
