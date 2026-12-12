{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetFirstPageFinite where

-- The actual finite indexed offset map preserves the original ordinary
-- initial-page coordinates.  This is induction on its original map,
-- including the non-judgmental zero-step path-iso normalization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Module using (LeftModuleEquiv)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso; path-iso-refl)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Coordinates
import Hopf.StableRecognitionOffsetFirstPageStep as Step
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Offset

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (p q : ℕ) where
  private
    module C = Coordinates.At B F connected p q
    module S = Step.At B F connected p q

  shift : ℕ → C.Index → C.Index
  shift amount (M , c) = height amount M , Shift.shift-height amount c

  equivalence : (amount : ℕ) (i : C.Index)
    → LeftModuleEquiv (C.module-at i) (C.module-at (shift amount i))
  equivalence amount (M , c) = Offset.Sections.E-equivalence (typ B) F amount M 0
    (Coordinates.a c) (Coordinates.k c)

  zero-value : (i : C.Index) (x : fst (C.module-at i))
    → fst (fst (equivalence zero i)) x ≡ x
  zero-value i x = cong (λ e → fst (LinearIso.forward e) x)
    (path-iso-refl (C.module-at i))

  successor-value : (amount : ℕ) (i : C.Index) (x : fst (C.module-at i))
    → fst (fst (equivalence (suc amount) i)) x
      ≡ fst (fst (equivalence amount (S.shift i))) (fst (S.map i) x)
  successor-value amount i x = refl

  private
    zero-coordinate : (i : C.Index) → C.ordinary (shift zero i) ≡ C.ordinary i
    zero-coordinate (M , c) = C.proof-independent (Coordinates.a c) (Coordinates.k c)
      (Coordinates.stage (Shift.shift-height zero c)) (Coordinates.stage c)
      (Coordinates.degree (Shift.shift-height zero c)) (Coordinates.degree c)

    successor-coordinate : (amount : ℕ) (i : C.Index)
      → C.ordinary (shift (suc amount) i) ≡ C.ordinary (shift amount (S.shift i))
    successor-coordinate amount (M , c) = C.proof-independent
      (height (suc amount) (Coordinates.a c)) (height (suc amount) (Coordinates.k c))
      (Coordinates.stage (Shift.shift-height (suc amount) c))
      (Coordinates.stage (Shift.shift-height amount (Shift.shift 1 c)))
      (Coordinates.degree (Shift.shift-height (suc amount) c))
      (Coordinates.degree (Shift.shift-height amount (Shift.shift 1 c)))

  formula : (amount : ℕ) (i : C.Index) (x : fst (C.module-at i))
    → Iso.fun (fst (C.ordinary (shift amount i))) (fst (fst (equivalence amount i)) x)
      ≡ Iso.fun (fst (C.ordinary i)) x
  formula zero i x = cong (λ e → Iso.fun (fst e) (fst (fst (equivalence zero i)) x))
      (zero-coordinate i)
    ∙ cong (Iso.fun (fst (C.ordinary i))) (zero-value i x)
  formula (suc amount) i x = cong
      (λ e → Iso.fun (fst e) (fst (fst (equivalence (suc amount) i)) x))
      (successor-coordinate amount i)
    ∙ cong (Iso.fun (fst (C.ordinary (shift amount (S.shift i))))) (successor-value amount i x)
    ∙ formula amount (S.shift i) (fst (S.map i) x)
    ∙ S.formula i x
