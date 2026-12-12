{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUniversalSurvivors where

-- The two specified fundamental classes survive from E2 to E_N.
-- The maps are the actual successive cycle-class insertions.  After
-- d_N the target cell is zero by genuine path-space convergence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc; injSuc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using () renaming (fone to one2)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose; linear-equivalence)
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionFiniteComparisonBounds as Bounds
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionPathPageConvergence as Convergence
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionBorelUniversalInitial as Initial
import Hopf.StableRecognitionBorelPageVanishing as Vanishing
import Hopf.StableRecognitionBorelGridZeros as Zeros
import Hopf.StableRecognitionBorelWindowConsequences as Consequence

private
  complement-positive : (a r N : ℕ) → a + r ≡ N → r < N → 0 < a
  complement-positive zero r N position below =
    Empty.rec (<-irrefl (subst (_< N) position below))
  complement-positive (suc a) r N position below = zero-<suc

  summand-below : (a r N : ℕ) → a + r ≡ N → 0 < r → a < N
  summand-below a r N position positive =
    subst2 _<_ (+-zero a) position (<-+ˡ {k = a} positive)

module InWindow (n D : ℕ) (degree-bound : suc (suc n) ≤ D) where
  module I = Initial.InWindow n D degree-bound
  open I using (m; N; B; m-positive; N-positive; source-total; target-total)
  module P = I.P
  module V = I.V
  module G = Grid.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing
  module Z = Zeros.Over Integral.ℤRing

  n-bound : n ≤ guard D
  n-bound = ≤-suc (≤-suc (≤-trans (≤-suc (≤-suc ≤-refl)) degree-bound))

  critical-pages : suc n ≤ guard D
  critical-pages = ≤-suc (≤-suc (≤-trans ≤-sucℕ degree-bound))

  degree-collar : N ≤ guard D
  degree-collar = ≤-suc (≤-suc degree-bound)

  before-pages : (s : ℕ) → s < n → suc s ≤ guard D
  before-pages s before = ≤-trans before n-bound

  before-old-pages : (s : ℕ) → s < n → s ≤ guard D
  before-old-pages s before = ≤-trans (<-weaken before) n-bound

  before-differential : (s : ℕ) → s < n → suc (suc s) < N
  before-differential s before = suc-≤-suc (suc-≤-suc before)

  module Before (s : ℕ) (before : s < n) where
    source-upper : isContr (fst (G.incoming s (P.page s) 0 m))
    source-upper = Z.incoming-outside s (P.page s) 0 m zero-<suc

    source-lower : isContr (fst (G.outgoing s (P.page s) 0 m))
    source-lower = Z.outgoing s (P.page s) 0 m neighbour
      where
      neighbour : (b : ℕ) → b + suc s ≡ m
        → isContr (fst (P.page s (suc (suc s)) b))
      neighbour b position = I.strip-zero s (suc (suc s)) b (before-old-pages s before)
        (subst (_≤ guard D) (sym (Bounds.outgoing-total 0 s b ∙ cong suc position))
          degree-collar)
        zero-<suc (before-differential s before)

    target-upper : isContr (fst (G.incoming s (P.page s) N 0))
    target-upper = Z.incoming s (P.page s) N 0 neighbour
      where
      neighbour : (a : ℕ) → a + suc (suc s) ≡ N
        → isContr (fst (P.page s a (suc s)))
      neighbour a position = I.strip-zero s a (suc s) (before-old-pages s before)
        (subst (_≤ guard D) (sym (injSuc (sym (+-suc a (suc s)) ∙ position))) source-total)
        (complement-positive a (suc (suc s)) N position (before-differential s before))
        (summand-below a (suc (suc s)) N position zero-<suc)

    target-lower : isContr (fst (G.outgoing s (P.page s) N 0))
    target-lower = Z.outgoing-outside s (P.page s) N 0 zero-<suc

    module Source = V.Survive s 0 m (before-pages s before) source-total source-upper source-lower
    module Target = V.Survive s N 0 (before-pages s before) target-total target-upper target-lower

  source-to-initial : (s : ℕ) → s ≤ n → LinearIso (P.page s 0 m) (P.page 0 0 m)
  source-to-initial zero bound = identity (P.page 0 0 m)
  source-to-initial (suc s) bound = compose (Before.Source.to-previous s bound)
    (source-to-initial s (<-weaken bound))

  target-to-initial : (s : ℕ) → s ≤ n → LinearIso (P.page s N 0) (P.page 0 N 0)
  target-to-initial zero bound = identity (P.page 0 N 0)
  target-to-initial (suc s) bound = compose (Before.Target.to-previous s bound)
    (target-to-initial s (<-weaken bound))

  opaque
    source-coordinates : GroupIso (LeftModule→Group (P.page n 0 m)) (AbGroup→Group ℤ/2)
    source-coordinates = compGroupIso (Consequence.group-iso (source-to-initial n ≤-refl))
      I.source-initial-coordinates

    target-coordinates : GroupIso (LeftModule→Group (P.page n N 0)) (AbGroup→Group ℤ/2)
    target-coordinates = compGroupIso (Consequence.group-iso (target-to-initial n ≤-refl))
      I.target-initial-coordinates

    source-fundamental : fst (P.page n 0 m)
    source-fundamental = fst (LinearIso.backward (source-to-initial n ≤-refl)) I.source-initial-class

    target-fundamental : fst (P.page n N 0)
    target-fundamental = fst (LinearIso.backward (target-to-initial n ≤-refl)) I.target-initial-class

    source-one : Iso.fun (fst source-coordinates) source-fundamental ≡ one2
    source-one = cong (Iso.fun (fst I.source-initial-coordinates))
      (LinearIso.section (source-to-initial n ≤-refl) _) ∙ I.source-initial-one

    target-one : Iso.fun (fst target-coordinates) target-fundamental ≡ one2
    target-one = cong (Iso.fun (fst I.target-initial-coordinates))
      (LinearIso.section (target-to-initial n ≤-refl) _) ∙ I.target-initial-one

    source-representative : source-fundamental
      ≡ fst (LinearIso.backward (source-to-initial n ≤-refl)) I.source-initial-class
    source-representative = refl

    target-representative : target-fundamental
      ≡ fst (LinearIso.backward (target-to-initial n ≤-refl)) I.target-initial-class
    target-representative = refl
  -- At offset N-1 every differential touching (N,0) has left/right
  -- neighbour outside the first quadrant.  Offset N is the already
  -- constructed stable page; this one actual survival step suffices.
  postcritical-target-zero : isContr (fst (P.page (suc n) N 0))
  postcritical-target-zero = isOfHLevelRespectEquiv 0
    (fst (linear-equivalence Post.to-previous)) stable
    where
    module C = Convergence.At B D
    module Post = V.Survive (suc n) N 0 degree-collar target-total
      (Z.incoming-outside (suc n) (P.page (suc n)) N 0 <-suc)
      (Z.outgoing-outside (suc n) (P.page (suc n)) N 0 zero-<suc)
    stable : isContr (fst (P.page N N 0))
    stable = C.stable N N 0 (Coordinates.selected D N N 0 degree-collar target-total)
      ≤-refl zero-≤ (subst (0 <_) (sym (+-zero N)) N-positive)

