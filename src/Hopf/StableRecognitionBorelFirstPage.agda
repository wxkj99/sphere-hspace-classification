{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelFirstPage where

-- The physical selected E2 page is the actual ordinary coefficient
-- cohomology.  Both Nat-index transports are explicit; the fiber of
-- the path fibration is then changed to K_m by the actual EM loop Iso.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionFirstPageOrdinary as Ordinary
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedCoordinates as Coordinate
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFiniteCoefficientCoordinates as Coefficient
import Hopf.StableRecognitionBorelEMLowDegree as Low

private
  stage-shape : (j p : ℕ) → suc (suc (suc (j + p))) ≡ j + p + 3
  stage-shape j p = solveℕ!

  degree-shape : (j p q : ℕ) → suc (suc (suc (j + p))) + q ≡ (j + 0) + (p + q + 3)
  degree-shape j p q = solveℕ!

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (D p q : ℕ) (total : p + q ≤ guard D) where
  module P = Finite.At (typ B) F D

  position : Coordinates (offset D) 0 p q
  position = Coordinate.selected D 0 p q zero-≤ total

  j : ℕ
  j = Coordinates.k position

  module N = Pages.Normalized (typ B) F j p q
  module O = Ordinary.At B F connected j p q

  stage-position : N.a ≡ Coordinates.a position
  stage-position = stage-shape j p ∙ sym (Coordinate.target-column position)

  height-position : N.M ≡ offset D
  height-position = Mapping.height-sum N.a q ∙ degree-shape j p q ∙ Coordinates.degree position

  opaque
    ordinary : GroupIso (LeftModule→Group (P.page 0 p q))
      (AbGroup→Group (E.coHomGr p (E.coHomGr q ℤ/2 (F (pt B))) (typ B)))
    ordinary = subst2 (λ M a → GroupIso
        (LeftModule→Group (Pages.Sections.E (typ B) F M 0 a j))
        (AbGroup→Group (E.coHomGr p (E.coHomGr q ℤ/2 (F (pt B))) (typ B))))
      height-position stage-position O.actual-first-page

module PathFibration (m : ℕ) (positive : 0 < m) (D p q : ℕ)
  (total : p + q ≤ guard D) where
  B : Pointed₀
  B = EM∙ ℤ/2 (suc m)

  module F = Path.At B

  simply-connected : isConnected 3 (typ B)
  simply-connected = Low.lower-connected 3 (suc (suc m))
    (suc-≤-suc (suc-≤-suc positive)) (Low.connected (suc m))

  module Initial = At B F.Fiber simply-connected D p q total
  module P = Initial.P

  fiber-coordinates = E.coHomEquiv {G = ℤ/2} q (Iso-EM-ΩEM+1 {G = ℤ/2} m)

  module Change = Coefficient.Change (typ B) p
    (E.coHomGr q ℤ/2 (F.Fiber (pt B))) (E.coHomGr q ℤ/2 (Low.K m)) fiber-coordinates

  opaque
    ordinary : GroupIso (LeftModule→Group (P.page 0 p q))
      (AbGroup→Group (E.coHomGr p (E.coHomGr q ℤ/2 (Low.K m)) (typ B)))
    ordinary = compGroupIso Initial.ordinary Change.changeGroupIso

    actual-coefficient-map : (x : fst (P.page 0 p q))
      → Iso.fun (fst ordinary) x ≡ Change.F.map (Iso.fun (fst Initial.ordinary) x)
    actual-coefficient-map x = refl
