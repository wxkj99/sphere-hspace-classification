{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetFirstPageCoordinates where

-- Ordinary coordinates for ANY actual initial-page index satisfying
-- the two physical degree equations.  This extends the bounded selected
-- wrapper without choosing a different coefficient decoder.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Module using (LeftModule; LeftModule→Group)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedCoordinates as Position
import Hopf.StableRecognitionOffsetCoordinateDecision as Decision
import Hopf.StableRecognitionFirstPageOrdinary as First
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionIntegralModules as Integral

private
  stage-shape : (j p : ℕ) → suc (suc (suc (j + p))) ≡ j + p + 3
  stage-shape j p = solveℕ!

  degree-shape : (j p q : ℕ)
    → suc (suc (suc (j + p))) + q ≡ (j + 0) + (p + q + 3)
  degree-shape j p q = solveℕ!

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (p q : ℕ) where
  private
    module N (j : ℕ) = Pages.Normalized (typ B) F j p q
    module O (j : ℕ) = First.At B F connected j p q

  Index : Type
  Index = Σ[ M ∈ ℕ ] Coordinates M 0 p q

  module-at : Index → LeftModule Integral.ℤRing ℓ-zero
  module-at (M , c) = Pages.Sections.E (typ B) F M 0 (Coordinates.a c) (Coordinates.k c)

  TargetGroup : Group ℓ-zero
  TargetGroup = AbGroup→Group (Cohomology.coHomGr p
    (Cohomology.coHomGr q ℤ/2 (F (pt B))) (typ B))

  canonical : ℕ → Index
  fst (canonical j) = N.M j
  snd (canonical j) .Coordinates.a = N.a j
  snd (canonical j) .Coordinates.k = j
  snd (canonical j) .Coordinates.stage = cong (_+ q) (+-zero (N.a j))
    ∙ sym (Height.height-sum (N.a j) q)
  snd (canonical j) .Coordinates.degree =
    sym (Height.height-sum (N.a j) q ∙ degree-shape j p q)

  height-position : ∀ {M} (c : Coordinates M 0 p q) → N.M (Coordinates.k c) ≡ M
  height-position c = Height.height-sum (N.a (Coordinates.k c)) q
    ∙ degree-shape (Coordinates.k c) p q ∙ Coordinates.degree c

  stage-position : ∀ {M} (c : Coordinates M 0 p q) → N.a (Coordinates.k c) ≡ Coordinates.a c
  stage-position c = stage-shape (Coordinates.k c) p ∙ sym (Position.target-column c)

  canonical-path : (i : Index) → canonical (Coordinates.k (snd i)) ≡ i
  canonical-path (M , c) = ΣPathP (height-position c ,
    isProp→PathP (λ i → Decision.is-prop {M = height-position c i} {s = 0} {p = p} {q = q}) _ _)

  ordinary : (i : Index) → GroupIso (LeftModule→Group (module-at i)) TargetGroup
  ordinary (M , c) = subst2 (λ height stage → GroupIso
      (LeftModule→Group (Pages.Sections.E (typ B) F height 0 stage (Coordinates.k c)))
      TargetGroup)
    (height-position c) (stage-position c) (O.actual-first-page (Coordinates.k c))

  canonical-coordinate : (j : ℕ) → ordinary (canonical j) ≡ O.actual-first-page j
  canonical-coordinate j = cong₂
      (λ (height : N.M j ≡ N.M j) (stage : N.a j ≡ N.a j) → subst2 (λ M a → GroupIso
        (LeftModule→Group (Pages.Sections.E (typ B) F M 0 a j)) TargetGroup)
        height stage (O.actual-first-page j))
      (isSetℕ _ _ (height-position (snd (canonical j))) refl)
      (isSetℕ _ _ (stage-position (snd (canonical j))) refl)
    ∙ transportRefl (O.actual-first-page j)

  proof-independent : ∀ {M} (a k : ℕ)
    (stage₀ stage₁ : (a + 0) + q ≡ M)
    (degree₀ degree₁ : (k + 0) + (p + q + 3) ≡ M)
    → ordinary (M , record { a = a ; k = k ; stage = stage₀ ; degree = degree₀ })
      ≡ ordinary (M , record { a = a ; k = k ; stage = stage₁ ; degree = degree₁ })
  proof-independent {M} a k stage₀ stage₁ degree₀ degree₁ i = ordinary
    (M , record
      { a = a ; k = k
      ; stage = isSetℕ _ _ stage₀ stage₁ i
      ; degree = isSetℕ _ _ degree₀ degree₁ i
      })
