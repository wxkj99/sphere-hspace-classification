{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetFirstPagePhysical where

-- The SAME global offset maps and their SAME literal additive inverse
-- preserve ordinary E2 coordinates.  These are coordinates of the
-- physical selected page, not newly chosen equivalent page maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.Module using (LeftModule)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso; path-iso)
open import Hopf.StableRecognitionMappingCoefficients using (height; height-sum)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Coordinates
import Hopf.StableRecognitionOffsetFirstPageFinite as Finite
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionOffsetCoordinateDecision as Decision
import Hopf.StableRecognitionModuleFunctionCoordinates as Natural
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionWhiteheadOffsetGridMap as Forward
import Hopf.StableRecognitionWhiteheadOffsetInverseGrid as Inverse
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Additive

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (p q : ℕ) where
  private
    module C = Coordinates.At B F connected p q
    module T = Finite.At B F connected p q
    module P = Physical.Sections (typ B) F

  page-at : C.Index → LeftModule Integral.ℤRing ℓ-zero
  page-at (M , c) = P.page M 0 p q

  decode : (i : C.Index) → fst (page-at i) → fst C.TargetGroup
  decode (M , c) x = Iso.fun (fst (C.ordinary (M , c)))
    (fst (LinearIso.forward (P.coordinate c)) x)

  decode-independent : ∀ {M} (c d : Coordinates M 0 p q)
    (x : fst (P.page M 0 p q)) → decode (M , c) x ≡ decode (M , d) x
  decode-independent {M} c d x = cong (λ e → decode (M , e) x) (Decision.is-prop c d)

  decode-native : ∀ {M} (c : Coordinates M 0 p q) (x : fst (C.module-at (M , c)))
    → decode (M , c) (fst (LinearIso.backward (P.coordinate c)) x)
      ≡ Iso.fun (fst (C.ordinary (M , c))) x
  decode-native {M} c x = cong (Iso.fun (fst (C.ordinary (M , c))))
    (LinearIso.section (P.coordinate c) x)

  height-formula : (amount : ℕ) (i : C.Index) (x : fst (page-at i))
    → decode (T.shift amount i)
        (fst (fst (P.height-equivalence amount (snd i))) x)
      ≡ decode i x
  height-formula amount (M , c) x = cong (Iso.fun (fst (C.ordinary (T.shift amount (M , c)))))
      (LinearIso.section (P.coordinate (Shift.shift-height amount c))
        (fst (fst (T.equivalence amount (M , c))) (fst (LinearIso.forward (P.coordinate c)) x)))
    ∙ T.formula amount (M , c) (fst (LinearIso.forward (P.coordinate c)) x)

  global-forward : (amount : ℕ) (i : C.Index) (x : fst (page-at i))
    → decode (T.shift amount i)
        (fst (Forward.At.map (typ B) F amount (fst i) 0 p q) x)
      ≡ decode i x
  global-forward amount (M , c) x = cong (decode (T.shift amount (M , c)))
      (Forward.At.value (typ B) F amount M c x)
    ∙ height-formula amount (M , c) x

  height-inverse : (amount : ℕ) (i : C.Index) (x : fst (page-at (T.shift amount i)))
    → decode i (fst (Inverse.At.map (typ B) F amount (fst i) 0 p q) x)
      ≡ decode (T.shift amount i) x
  height-inverse amount (M , c) x =
    sym (global-forward amount (M , c) (fst (Inverse.At.map (typ B) F amount M 0 p q) x))
    ∙ cong (decode (T.shift amount (M , c))) (Inverse.At.section (typ B) F amount M c x)

  additive-shift : ℕ → C.Index → C.Index
  additive-shift amount (M , c) = amount + M , Shift.shift amount c

  private
    module N = Natural.At page-at (fst C.TargetGroup) decode

    index-path : (amount : ℕ) (i : C.Index) → T.shift amount i ≡ additive-shift amount i
    index-path amount (M , c) = ΣPathP (height-sum amount M ,
      isProp→PathP (λ _ → Decision.is-prop) _ _)

  literal-inverse : (amount : ℕ) (i : C.Index) (x : fst (page-at (additive-shift amount i)))
    → decode i (fst (Additive.At.map (typ B) F amount (fst i) 0 p q) x)
      ≡ decode (additive-shift amount i) x
  literal-inverse amount i x = height-inverse amount i
      (fst (LinearIso.forward (path-iso (cong page-at (sym (index-path amount i))))) x)
    ∙ N.forward (sym (index-path amount i)) x

  -- The target may have ANY actual native Coordinates at amount + M.
  -- This is the form used by a geometric product at its original target
  -- indices before folding it to the fixed M physical grid.
  fold-native : (amount : ℕ) {M : ℕ} (c : Coordinates M 0 p q)
    (d : Coordinates (amount + M) 0 p q) (x : fst (C.module-at (amount + M , d)))
    → decode (M , c)
        (fst (Additive.At.map (typ B) F amount M 0 p q)
          (fst (LinearIso.backward (P.coordinate d)) x))
      ≡ Iso.fun (fst (C.ordinary (amount + M , d))) x
  fold-native amount {M} c d x = literal-inverse amount (M , c)
      (fst (LinearIso.backward (P.coordinate d)) x)
    ∙ decode-independent (Shift.shift amount c) d (fst (LinearIso.backward (P.coordinate d)) x)
    ∙ decode-native d x
