{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetFirstPageStep where

-- The original one-step indexed offset map preserves ordinary E2
-- coordinates at EVERY valid physical index, not only one normal form.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group; LeftModuleHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Coordinates
import Hopf.StableRecognitionWhiteheadFirstPageOffset as Calculation
import Hopf.StableRecognitionWhiteheadRaiseSectionsNormalization as Normalization
import Hopf.StableRecognitionWhiteheadOffsetPages as Offset
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionFirstPageOrdinary as First

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (p q : ℕ) where
  private
    module C = Coordinates.At B F connected p q
    module N (j : ℕ) = Pages.Normalized (typ B) F j p q
    module O (j : ℕ) = First.At B F connected j p q
    module R (j : ℕ) = Calculation.At B F connected j p q

  shift : C.Index → C.Index
  shift (M , c) = suc M , Shift.shift 1 c

  map : (i : C.Index) → LeftModuleHom (C.module-at i) (C.module-at (shift i))
  map (M , c) = Offset.Sections.E-map (typ B) F M 0 (Coordinates.a c) (Coordinates.k c)

  private
    canonical-target : (j : ℕ) → C.ordinary (shift (C.canonical j)) ≡ R.target-coordinate j
    canonical-target j = cong₂
        (λ (height : N.M (suc j) ≡ suc (N.M j))
           (stage : N.a (suc j) ≡ suc (N.a j))
          → subst2 (λ M a → GroupIso
            (LeftModule→Group (Pages.Sections.E (typ B) F M 0 a (suc j))) C.TargetGroup)
            height stage (O.actual-first-page (suc j)))
        (isSetℕ _ _ (C.height-position (snd (shift (C.canonical j))))
          (Normalization.At.degree (typ B) F (j + p) q))
        (isSetℕ _ _ (C.stage-position (snd (shift (C.canonical j)))) refl)
      ∙ fromPathP (R.target-path j)

    Property : C.Index → Type
    Property i = (x : fst (C.module-at i))
      → Iso.fun (fst (C.ordinary (shift i))) (fst (map i) x)
        ≡ Iso.fun (fst (C.ordinary i)) x

    canonical-formula : (j : ℕ) → Property (C.canonical j)
    canonical-formula j x =
      cong (λ e → Iso.fun (fst e) (fst (map (C.canonical j)) x)) (canonical-target j)
      ∙ R.formula j x
      ∙ cong (λ e → Iso.fun (fst e) x) (sym (C.canonical-coordinate j))

  formula : (i : C.Index) → Property i
  formula i = transport (cong Property (C.canonical-path i))
    (canonical-formula (Coordinates.k (snd i)))
