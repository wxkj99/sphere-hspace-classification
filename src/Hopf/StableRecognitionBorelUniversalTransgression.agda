{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUniversalTransgression where

-- The universal fundamental transgression on the ACTUAL geometric
-- pages.  The nonzero differential is forced by path-space convergence
-- and the independently proved low-degree EM coordinates.  Both named
-- classes are the successive actual cycle classes of identity maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup using (AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; invGroupIso; GroupIso→GroupHom)
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedGridCoherence as Coherence
import Hopf.StableRecognitionBorelUniversalSurvivors as Survivors
import Hopf.StableRecognitionBorelUniversalInitial as Initial
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelGridZeros as Zeros
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionBorelWindowConsequences as Consequence

module InWindow (n D : ℕ) (degree-bound : suc (suc n) ≤ D) where
  open Initial.InWindow n D degree-bound using (m; N; B; source-total; target-total)
  module P = Finite.At (typ B) (Path.At.Fiber B) D
  module Z = Zeros.Over Integral.ℤRing

  -- Export only the actual survivor interface consumed here.  Applying
  -- the whole survivor module again would copy every public geometric
  -- submodule, although only these named maps and equations are needed.
  module S where
    critical-pages : suc n ≤ guard D
    critical-pages = Survivors.InWindow.critical-pages n D degree-bound

    postcritical-target-zero : isContr (fst (P.page (suc n) N 0))
    postcritical-target-zero = Survivors.InWindow.postcritical-target-zero n D degree-bound

    source-coordinates : GroupIso (LeftModule→Group (P.page n 0 m)) (AbGroup→Group ℤ/2)
    source-coordinates = Survivors.InWindow.source-coordinates n D degree-bound

    target-coordinates : GroupIso (LeftModule→Group (P.page n N 0)) (AbGroup→Group ℤ/2)
    target-coordinates = Survivors.InWindow.target-coordinates n D degree-bound

    source-fundamental : fst (P.page n 0 m)
    source-fundamental = Survivors.InWindow.source-fundamental n D degree-bound

    target-fundamental : fst (P.page n N 0)
    target-fundamental = Survivors.InWindow.target-fundamental n D degree-bound

    source-one : Iso.fun (fst source-coordinates) source-fundamental ≡ one2
    source-one = Survivors.InWindow.source-one n D degree-bound

    target-one : Iso.fun (fst target-coordinates) target-fundamental ≡ one2
    target-one = Survivors.InWindow.target-one n D degree-bound

    source-to-initial : (r : ℕ) → r ≤ n → LinearIso (P.page r 0 m) (P.page 0 0 m)
    source-to-initial = Survivors.InWindow.source-to-initial n D degree-bound

    target-to-initial : (r : ℕ) → r ≤ n → LinearIso (P.page r N 0) (P.page 0 N 0)
    target-to-initial = Survivors.InWindow.target-to-initial n D degree-bound

    module I where
      source-initial-class : fst (P.page 0 0 m)
      source-initial-class = Initial.InWindow.source-initial-class n D degree-bound
      target-initial-class : fst (P.page 0 N 0)
      target-initial-class = Initial.InWindow.target-initial-class n D degree-bound

    source-representative : source-fundamental
      ≡ fst (LinearIso.backward (source-to-initial n ≤-refl)) I.source-initial-class
    source-representative = Survivors.InWindow.source-representative n D degree-bound

    target-representative : target-fundamental
      ≡ fst (LinearIso.backward (target-to-initial n ≤-refl)) I.target-initial-class
    target-representative = Survivors.InWindow.target-representative n D degree-bound

  module Target = P.Step n N 0 S.critical-pages target-total
  module Source = P.Step n 0 m S.critical-pages source-total

  source-coordinate : LinearIso (P.page n 0 m) (Window.upper Target.native)
  source-coordinate = P.coordinate (Coordinates.incoming Target.next-position 0 refl)

  lower-zero : isContr (fst (Window.lower Target.native))
  lower-zero = isOfHLevelRespectEquiv 0
    (fst (linear-equivalence Target.lower-coordinate))
    (Z.outgoing-outside n (P.page n) N 0 zero-<suc)

  homology-zero : isContr (Homology.H Target.native)
  homology-zero = isOfHLevelRespectEquiv 0
    (fst (linear-equivalence Target.next-coordinate)) S.postcritical-target-zero

  native-surjective : isSurjection (fst (Window.up Target.native))
  native-surjective = Consequence.surjective-from-zero-homology {R = Integral.ℤRing}
    Target.native lower-zero homology-zero

  differential : LeftModuleHom (P.page n 0 m) (P.page n N 0)
  differential = compLeftModuleHom (LinearIso.forward source-coordinate)
    (compLeftModuleHom (Window.up Target.native) (LinearIso.backward Target.center-coordinate))

  differential-surjective : isSurjection (fst differential)
  differential-surjective y = PT.map encode-preimage
    (native-surjective (fst (LinearIso.forward Target.center-coordinate) y))
    where
    encode-preimage : fiber (fst (Window.up Target.native))
        (fst (LinearIso.forward Target.center-coordinate) y)
      → fiber (fst differential) y
    encode-preimage (x , equation) = fst (LinearIso.backward source-coordinate) x ,
      (cong (λ u → fst (LinearIso.backward Target.center-coordinate)
        (fst (Window.up Target.native) u)) (LinearIso.section source-coordinate x)
        ∙ cong (fst (LinearIso.backward Target.center-coordinate)) equation
        ∙ LinearIso.retract Target.center-coordinate y)

  -- This is also the outgoing differential of the source window,
  -- not an independently chosen arrow with the correct endpoints.
  module Same = Coherence.At (typ B) (Path.At.Fiber B) D n 0 0 S.critical-pages target-total source-total

  outgoing-formula : (v : fst (P.page n 0 m))
    → fst differential v ≡
      fst (LinearIso.backward (P.coordinate (Coordinates.outgoing Source.next-position 0 refl)))
        (fst (Window.down Source.native) (fst (LinearIso.forward Source.center-coordinate) v))
  outgoing-formula = Same.incoming-is-source-outgoing

  scalar-differential : AbGroupHom ℤ/2 ℤ/2
  scalar-differential = compGroupHom
    (GroupIso→GroupHom (invGroupIso S.source-coordinates))
    (compGroupHom (Consequence.group-hom {R = Integral.ℤRing} {A = P.page n 0 m} {B = P.page n N 0} differential) (GroupIso→GroupHom S.target-coordinates))

  scalar-surjective : isSurjection (fst scalar-differential)
  scalar-surjective y = PT.map encode-preimage
    (differential-surjective (Iso.inv (fst S.target-coordinates) y))
    where
    encode-preimage : fiber (fst differential) (Iso.inv (fst S.target-coordinates) y)
      → fiber (fst scalar-differential) y
    encode-preimage (x , equation) = Iso.fun (fst S.source-coordinates) x ,
      (cong (λ u → Iso.fun (fst S.target-coordinates) (fst differential u))
        (Iso.ret (fst S.source-coordinates) x)
        ∙ cong (Iso.fun (fst S.target-coordinates)) equation
        ∙ Iso.sec (fst S.target-coordinates) y)

  scalar-one : fst scalar-differential one2 ≡ one2
  scalar-one = Consequence.field-surjective-one scalar-differential scalar-surjective

  fundamental-transgression : fst differential S.source-fundamental ≡ S.target-fundamental
  fundamental-transgression = isoFunInjective (fst S.target-coordinates) _ _
    (sym (cong (λ u → Iso.fun (fst S.target-coordinates) (fst differential u))
      (Iso.ret (fst S.source-coordinates) S.source-fundamental))
      ∙ cong (fst scalar-differential) S.source-one ∙ scalar-one ∙ sym S.target-one)

