{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShiftDerived where

-- A specified equivalence derive(shift C) -> shift(derive C).
-- The i and k proofs retain the image-coordinate successor paths;
-- all their coherence is proved in the set of natural-number indices.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple; derive)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap)
import Hopf.StableRecognitionIndexedShift as Shift
import Hopf.StableRecognitionIndexedShiftWindow as Window
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences

module At {ℓ : Level} {R : Ring ℓ} {s : ℕ} (C : IndexedCouple R s) where
  private
    module A = Window.At C
    module C = IndexedCouple C

  module I (a k : ℕ) where
    private
      degree = suc (suc k)

    left : (x : fst (A.S.D' (suc a) k))
      → fst (fst (A.D-map a k) (fst (A.S.i' a k) x))
        ≡ fst (C.i (s + suc a) degree) (fst x)
    left x = cong (λ y → A.D.forward degree (A.pD a) (fst (C.i (suc (s + a)) degree) y))
        (A.ShiftImageNatural.forward-natural (suc k) (+-suc s a) x)
      ∙ sym (A.I.forward-natural degree (A.pD a)
        (A.D.forward degree (cong suc (+-suc s a)) (fst x)))
      ∙ cong (fst (C.i (s + suc a) degree))
        (A.D.round-trip degree (cong suc (+-suc s a)) (A.pV a) (fst x))

    right : (x : fst (A.S.D' (suc a) k))
      → fst (fst (A.T.i' (suc a) (suc k)) (fst (A.D-map (suc a) k) x))
        ≡ fst (C.i (s + suc a) degree) (fst x)
    right x = cong (fst (C.i (s + suc a) degree))
      (A.ImageNatural.forward-natural degree (+-suc s (suc a)) (fst (A.D-map (suc a) k) x)
        ∙ A.D.round-trip degree (A.pD (suc a)) (+-suc s (suc a)) (fst x))

    square : (x : fst (A.S.D' (suc a) k))
      → fst (A.D-map a k) (fst (A.S.i' a k) x)
        ≡ fst (A.T.i' (suc a) (suc k)) (fst (A.D-map (suc a) k) x)
    square x = A.T.Im.path (s + suc a) degree (left x ∙ sym (right x))

  module K (a k : ℕ) where
    private
      degree = suc (suc k)
      out = suc (A.t a)
      source-step = +-suc s (A.t a)
      target-step = +-suc s (A.t (suc a))
      target-out = cong (λ z → s + suc z) (+-suc (suc s) a)
      common = sym (cong suc source-step) ∙ A.pD out

      original : fst (A.S.E' a k) → fst (C.D (suc (A.n a)) degree)
      original x = fst (fst (A.S.Next.k' a k) x)

    left : (x : fst (A.S.E' a k))
      → fst (fst (A.D-map out k) (fst (A.S.k' a k) x))
        ≡ A.D.forward degree common (original x)
    left x = cong (A.D.forward degree (A.pD out))
        (A.ShiftImageNatural.backward-natural (suc k) source-step (fst (A.S.Next.k' a k) x))
      ∙ cong (A.D.forward degree (A.pD out))
        (A.D.backward-forward degree (cong suc source-step) (original x))
      ∙ A.D.composite degree (sym (cong suc source-step)) (A.pD out) common (original x)

    right : (x : fst (A.S.E' a k))
      → fst (fst (IndexedCouple.k (Shift.shift (derive C)) a k) (fst (A.E-map a k) x))
        ≡ A.D.forward degree common (original x)
    right x = A.ImageNatural.forward-natural degree target-out
        (fst (A.T.k' (suc a) (suc k)) (fst (A.E-map a k) x))
      ∙ cong (A.D.forward degree target-out)
        (A.ImageNatural.backward-natural degree target-step
          (fst (A.T.Next.k' (suc a) (suc k)) (fst (A.E-map a k) x)))
      ∙ cong (A.D.forward degree target-out)
        (A.D.backward-forward degree target-step
          (fst (fst (A.T.Next.k' (suc a) (suc k)) (fst (A.E-map a k) x))))
      ∙ cong (λ y → A.D.forward degree target-out (A.D.forward degree (sym target-step) y))
        (sym (cong fst (A.Next.k-square a k x)))
      ∙ cong (A.D.forward degree target-out)
        (A.D.composite degree (A.pW a) (sym target-step) (A.pW a ∙ sym target-step) (original x))
      ∙ A.D.composite degree (A.pW a ∙ sym target-step) target-out common (original x)

    square : (x : fst (A.S.E' a k))
      → fst (A.D-map out k) (fst (A.S.k' a k) x)
        ≡ fst (IndexedCouple.k (Shift.shift (derive C)) a k) (fst (A.E-map a k) x)
    square x = A.T.Im.path (s + suc out) degree (left x ∙ sym (right x))

  map : IndexedMap (derive (Shift.shift C)) (Shift.shift (derive C))
  map .IndexedMap.D-map = A.D-map
  map .IndexedMap.E-map = A.E-map
  map .IndexedMap.i-square = I.square
  map .IndexedMap.j-square = A.Next.j-square
  map .IndexedMap.k-square = K.square

  equivalence : Equivalences.IsEquivalence map
  equivalence .Equivalences.IsEquivalence.D = A.D-isEquiv
  equivalence .Equivalences.IsEquivalence.E = A.E-isEquiv
