{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedTowerPages where

-- The indexed engine is instantiated with the actual section tower and
-- its actual long exact sequences. No exact-couple, page, or exactness
-- input is supplied by the caller. Every D term is a Z-module, without
-- any exponent-two assumption on the homotopy group.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; Group→AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (π-comm)
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCouple using (ExactAt)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionWhiteheadLES as Actual
import Hopf.StableRecognitionWhiteheadFirstDifferential as First
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionIntegralModules as Integral

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module Sequence (a : ℕ) = Actual.Sections B F M a
  module Initial = First.Sections B F M

  D₂ : (a k : ℕ) → AbGroup ℓ-zero
  D₂ a k = Group→AbGroup (Sequence.lower-group a (suc k)) (π-comm k)

  initial : Indexed.IndexedCouple Integral.ℤRing zero
  initial .Indexed.IndexedCouple.D a k = Integral.integral (D₂ a k)
  initial .Indexed.IndexedCouple.E a k = Integral.integral (Initial.E₂ a k)
  initial .Indexed.IndexedCouple.i a k = Integral.linear (Sequence.descend a (suc k))
  initial .Indexed.IndexedCouple.j a k = Integral.linear (Sequence.boundary a (suc k))
  initial .Indexed.IndexedCouple.k a k = Integral.linear (Sequence.include a (suc k))
  initial .Indexed.IndexedCouple.i-j a k .ExactAt.zero x =
    Sequence.image-descend-to-kernel-boundary a (suc k) _ PT.∣ x , refl ∣₁
  initial .Indexed.IndexedCouple.i-j a k .ExactAt.preimage =
    Sequence.kernel-boundary-to-image-descend a (suc k)
  initial .Indexed.IndexedCouple.j-k a k .ExactAt.zero x =
    Sequence.image-boundary-to-kernel-include a (suc k) _ PT.∣ x , refl ∣₁
  initial .Indexed.IndexedCouple.j-k a k .ExactAt.preimage =
    Sequence.kernel-include-to-image-boundary a (suc k)
  initial .Indexed.IndexedCouple.k-i a k .ExactAt.zero x =
    Sequence.image-include-to-kernel-descend a (suc k) _ PT.∣ x , refl ∣₁
  initial .Indexed.IndexedCouple.k-i a k .ExactAt.preimage =
    Sequence.kernel-descend-to-image-include a (suc k)

  page : (s : ℕ) → Indexed.IndexedCouple Integral.ℤRing s
  page s = Indexed.iterate s initial

  D E : (s a k : ℕ) → LeftModule Integral.ℤRing ℓ-zero
  D s = Indexed.IndexedCouple.D (page s)
  E s = Indexed.IndexedCouple.E (page s)

  differential : (s a k : ℕ) → LeftModuleHom (E s a (suc k))
    (E s (suc (s + a)) k)
  differential s = Indexed.At.differential (page s)

  window : (s a k : ℕ) → Window {R = Integral.ℤRing}
  window s = Indexed.At.window (page s)

  next-page : (s a k : ℕ)
    → E (suc s) a k ≡ Homology.H-module (window s a k)
  next-page s a k = refl

  -- This representative formula pins down d₂ to the actual LES maps.
  d₂-normalization : (a k : ℕ) (x : fst (E zero a (suc k)))
    → fst (differential zero a k) x ≡ fst (Initial.d₂ a k) x
  d₂-normalization a k x = refl

-- In the stable range this is the actual normalized E₂ identification,
-- using the same layer map and the same EM loop decoder as the geometry.
module Normalized (B : Type) (F : B → Type) (j p q : ℕ) where
  a : ℕ
  a = suc (suc (suc (j + p)))

  M : ℕ
  M = Mapping.height a q

  module S = Sections B F M
  module L = Layers.FirstPage B F j p q

  E₂-coordinates : GroupIso (LeftModule→Group (S.E zero a j))
    (AbGroup→Group L.LocalCohomologyGroup)
  E₂-coordinates = L.actual-first-page-group
