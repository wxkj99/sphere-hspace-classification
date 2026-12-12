{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRootCoverMaps where

-- The bottom-first composites obtained from the actual image engine
-- equal the canonical Whitehead cover. This is a pointed equality,
-- including the unit/associativity paths at the distinguished point.

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (πHom)
open import Hopf.StableRecognitionDerivedIndices using (target-stage; source-stage; homotopy-index)
open import Hopf.StableRecognitionIndexedRootTransitions using (target-successor)
import Hopf.StableRecognitionDerivedRootPointedMaps as Root
import Hopf.StableRecognitionHomotopyCoordinates as Coordinate
import Hopf.StableRecognitionWhiteheadCoverMaps as Cover

source-length : (s a : ℕ) → source-stage s a ≡ s + target-stage s a
source-length zero a = refl
source-length (suc s) a = source-length s (suc (s + a))
  ∙ cong (s +_) (target-successor s (s + a))
  ∙ +-suc s (target-stage s (s + a))

stage-bound : (s a : ℕ) → target-stage s a ≤ source-stage s a
stage-bound s a = s , sym (source-length s a)

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module R = Root.Sections B F M
  module C = Cover.Sections B F M

  target-change : {a b : ℕ} (p : a ≡ b) (z : ℕ) (az : a ≤ z) (bz : b ≤ z)
    → Coordinate.pointed-carry (cong C.stage p) ∘∙ C.map a z az ≡ C.map b z bz
  target-change {a} p z az = J (λ b p → (bz : b ≤ z)
      → Coordinate.pointed-carry (cong C.stage p) ∘∙ C.map a z az ≡ C.map b z bz)
    (λ bz → cong (_∘∙ C.map a z az) (Coordinate.pointed-carry-refl (C.stage a))
      ∙ ∘∙-idʳ (C.map a z az) ∙ C.bound-independent a z az bz) p

  normalization : (s a : ℕ)
    → R.map s a ≡ C.map (target-stage s a) (source-stage s a) (stage-bound s a)
  normalization zero a = sym (C.identity a)
  normalization (suc s) a =
    cong₂ _∘∙_ (sym (C.adjacent lower))
      (cong (Coordinate.pointed-carry (cong C.stage path) ∘∙_) (normalization s upper)
        ∙ target-change path source previous-bound shifted-bound)
    ∙ C.composition lower (suc lower) source ≤-sucℕ shifted-bound
    ∙ C.bound-independent lower source (≤-trans ≤-sucℕ shifted-bound) (stage-bound (suc s) a)
    where
    upper = suc (s + a)
    lower = target-stage s (s + a)
    source = source-stage s upper
    path = target-successor s (s + a)
    previous-bound = stage-bound s upper
    shifted-bound : suc lower ≤ source
    shifted-bound = subst (_≤ source) path previous-bound

  canonical-transition-value : (s a k : ℕ) (x : fst (R.R.Source s a k))
    → fst (R.R.transition s a k) x
      ≡ fst (πHom (suc (homotopy-index s k))
          (C.map (target-stage s a) (source-stage s a) (stage-bound s a))) x
  canonical-transition-value s a k x = R.transition-value s a k x
    ∙ cong (λ f → fst (πHom (suc (homotopy-index s k)) f) x) (normalization s a)
