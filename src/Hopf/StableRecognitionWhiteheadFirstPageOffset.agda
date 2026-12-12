{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadFirstPageOffset where

-- Connect the normalized calculation to the original indexed page-map
-- and ordinary coefficient trivialization.  This is its actual s=0
-- function, not an independently chosen equivalent map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionWhiteheadFirstPageRaise as Calculation
import Hopf.StableRecognitionWhiteheadRaiseSectionsNormalization as Normalize
import Hopf.StableRecognitionWhiteheadOffsetPages as Offset
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionFirstPageOrdinary as First
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionDerivedTowerPages as Pages

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (j p q : ℕ) where
  private
    module C = Calculation.At (typ B) F j p q
    module N = Normalize.At (typ B) F (j + p) q
    module S = First.At B F connected j p q
    module T = First.At B F connected (suc j) p q
    module H = Trivialization.Trivialize B connected S.P.L.Coefficient
    module O = Offset.Sections (typ B) F N.M

  a M : ℕ
  a = N.a
  M = N.M

  target-coordinate : GroupIso
    (LeftModule→Group (Pages.Sections.E (typ B) F (suc M) 0 (suc a) (suc j)))
    (AbGroup→Group (Cohomology.coHomGr p
      (Cohomology.coHomGr q ℤ/2 (F (pt B))) (typ B)))
  target-coordinate = compGroupIso C.target-coordinate (H.cohomology p)

  target-path : PathP
    (λ i → GroupIso
      (LeftModule→Group (Pages.Sections.E (typ B) F (N.degree i) 0 (suc a) (suc j)))
      (AbGroup→Group (Cohomology.coHomGr p
        (Cohomology.coHomGr q ℤ/2 (F (pt B))) (typ B))))
    T.actual-first-page target-coordinate
  target-path i = compGroupIso (C.target-path i) (H.cohomology p)

  formula : (x : fst (Pages.Sections.E (typ B) F M 0 a j))
    → Iso.fun (fst target-coordinate) (fst (O.E-map 0 a j) x)
      ≡ Iso.fun (fst S.actual-first-page) x
  formula x = cong (Iso.fun (fst (H.cohomology p))) (C.value x)
