{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShiftWindowCoordinates where

-- The center of the actual repeated-shift WindowMap is exactly the
-- standalone E-coordinate, followed by its explicit center-index path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
import Hopf.StableRecognitionIndexedCouple as Indexed
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIndexedShiftFinite as Repeated
import Hopf.StableRecognitionIndexedShiftWindow as One
import Hopf.StableRecognitionIndexedShiftWindowFinite as ShiftWindows
import Hopf.StableRecognitionSetLinearCoordinates as Coordinate

module At {ℓ : Level} {R : Ring ℓ} {s : ℕ} (C : IndexedCouple R s) where
  private
    module C = IndexedCouple C
    module E = Coordinate.On (isSet× isSetℕ isSetℕ) (λ v → C.E (fst v) (snd v))

  t : ℕ → ℕ
  t a = suc (s + a)

  stage : (amount a : ℕ) → height amount (t a) ≡ t (height amount a)
  stage zero a = refl
  stage (suc amount) a = cong (height amount) (One.At.pV C a) ∙ stage amount (suc a)

  degree : (amount k : ℕ) → height amount (suc k) ≡ suc (height amount k)
  degree zero k = refl
  degree (suc amount) k = degree amount (suc k)

  center-index : (amount a k : ℕ)
    → (height amount (t a) , height amount (suc k)) ≡ (t (height amount a) , suc (height amount k))
  center-index amount a k i = stage amount a i , degree amount k i

  decode : (amount a k : ℕ) → LeftModuleHom (IndexedCouple.E (Repeated.repeat amount C) a k)
    (C.E (height amount a) (height amount k))
  decode amount a k = LinearIso.forward (path-iso (Repeated.E-coordinate amount C a k))

  private
    module Natural (amount : ℕ) = Reindex
      (λ v → IndexedCouple.E (Repeated.repeat amount C) (fst v) (snd v))
      (λ v → C.E (height amount (fst v)) (height amount (snd v)))
      (λ v → decode amount (fst v) (snd v))

  center-value : (amount a k : ℕ)
    (x : fst (Window.center (Indexed.At.window (Repeated.repeat amount C) a k)))
    → fst (WindowMap.center-map (ShiftWindows.At.map C amount a k)) x
      ≡ E.forward (center-index amount a k) (fst (decode amount (t a) (suc k)) x)
  center-value zero a k x = sym (E.forward-refl (fst (decode zero (t a) (suc k)) x)
    ∙ cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (C.E (t a) (suc k))))
  center-value (suc amount) a k x =
    center-value amount (suc a) (suc k)
      (fst (WindowMap.center-map (One.At.Next.window-map (Repeated.repeat amount C) a k)) x)
    ∙ cong (E.forward (center-index amount (suc a) (suc k)))
        (Natural.forward-natural amount (λ i → One.At.pV C a i , suc (suc k)) x)
    ∙ E.composite
        (λ i → height amount (One.At.pV C a i) , height amount (suc (suc k)))
        (center-index amount (suc a) (suc k)) (center-index (suc amount) a k)
        (fst (decode (suc amount) (t a) (suc k)) x)

  upper-degree : (amount k : ℕ) → height amount (suc (suc k)) ≡ suc (suc (height amount k))
  upper-degree amount k = degree amount (suc k) ∙ cong suc (degree amount k)

  upper-index : (amount a k : ℕ)
    → (height amount a , height amount (suc (suc k))) ≡ (height amount a , suc (suc (height amount k)))
  upper-index amount a k i = height amount a , upper-degree amount k i

  upper-value : (amount a k : ℕ)
    (x : fst (Window.upper (Indexed.At.window (Repeated.repeat amount C) a k)))
    → fst (WindowMap.upper-map (ShiftWindows.At.map C amount a k)) x
      ≡ E.forward (upper-index amount a k) (fst (decode amount a (suc (suc k))) x)
  upper-value zero a k x = sym
    (E.coherent (upper-index zero a k) refl (fst (decode zero a (suc (suc k))) x)
      ∙ E.forward-refl (fst (decode zero a (suc (suc k))) x)
      ∙ cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (C.E a (suc (suc k)))))
  upper-value (suc amount) a k x = upper-value amount (suc a) (suc k) x

  lower-stage : (amount a : ℕ) → height amount (t (t a)) ≡ t (t (height amount a))
  lower-stage zero a = refl
  lower-stage (suc amount) a = cong (height amount) (One.At.pW C a) ∙ lower-stage amount (suc a)

  lower-index : (amount a k : ℕ)
    → (height amount (t (t a)) , height amount k) ≡ (t (t (height amount a)) , height amount k)
  lower-index amount a k i = lower-stage amount a i , height amount k

  lower-value : (amount a k : ℕ)
    (x : fst (Window.lower (Indexed.At.window (Repeated.repeat amount C) a k)))
    → fst (WindowMap.lower-map (ShiftWindows.At.map C amount a k)) x
      ≡ E.forward (lower-index amount a k) (fst (decode amount (t (t a)) k) x)
  lower-value zero a k x = sym (E.forward-refl (fst (decode zero (t (t a)) k) x)
    ∙ cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (C.E (t (t a)) k)))
  lower-value (suc amount) a k x = lower-value amount (suc a) (suc k)
      (fst (WindowMap.lower-map (One.At.Next.window-map (Repeated.repeat amount C) a k)) x)
    ∙ cong (E.forward (lower-index amount (suc a) (suc k)))
        (Natural.forward-natural amount (λ i → One.At.pW C a i , suc k) x)
    ∙ E.composite
        (λ i → height amount (One.At.pW C a i) , height amount (suc k))
        (lower-index amount (suc a) (suc k)) (lower-index (suc amount) a k)
        (fst (decode (suc amount) (t (t a)) k) x)
