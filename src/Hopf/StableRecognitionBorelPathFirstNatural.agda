{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPathFirstNatural where

-- Actual selected E2 naturality after the EM-loop coordinates on both
-- fibers.  The coefficient homomorphism is pullback by the decoded
-- based fiber map, including transport along the supplied point path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (GroupHom≡; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelFirstPageNatural as Selected
import Hopf.StableRecognitionBorelConstantCoefficients as Coefficient

module At (m n : ℕ) (m-positive : 0 < m) (n-positive : 0 < n)
  (base : EM∙ ℤ/2 (suc n) →∙ EM∙ ℤ/2 (suc m))
  (D p q : ℕ) (total : p + q ≤ guard D) where
  private
    B = EM∙ ℤ/2 (suc m)
    A = EM∙ ℤ/2 (suc n)
    module P = Path.Map base
    module S = First.PathFibration m m-positive D p q total
    module T = First.PathFibration n n-positive D p q total
    module N = Selected.BasedFamilyMap B A P.T.Fiber P.S.Fiber
      S.simply-connected T.simply-connected base P.on-fiber D p q total

  actual-fiber-map : EM ℤ/2 n → EM ℤ/2 m
  actual-fiber-map z = Iso.inv (Iso-EM-ΩEM+1 {G = ℤ/2} m)
    (P.fiber-coordinate (Iso.fun (Iso-EM-ΩEM+1 {G = ℤ/2} n) z))

  coefficient : AbGroupHom (E.coHomGr q ℤ/2 (EM ℤ/2 m)) (E.coHomGr q ℤ/2 (EM ℤ/2 n))
  coefficient = E.coHomHom q actual-fiber-map

  private
    source-change = GroupEquiv→GroupHom S.fiber-coordinates
    target-change = GroupEquiv→GroupHom T.fiber-coordinates

    fiber-coordinate-square : (x : E.coHom q ℤ/2 (P.T.Fiber (pt B)))
      → E.coHomFun q (Iso.fun (Iso-EM-ΩEM+1 {G = ℤ/2} n))
          (E.coHomFun q N.base-fiber-map x)
        ≡ E.coHomFun q actual-fiber-map
          (E.coHomFun q (Iso.fun (Iso-EM-ΩEM+1 {G = ℤ/2} m)) x)
    fiber-coordinate-square = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (funExt λ z →
        sym (cong f (Iso.sec (Iso-EM-ΩEM+1 {G = ℤ/2} m)
          (P.fiber-coordinate (Iso.fun (Iso-EM-ΩEM+1 {G = ℤ/2} n) z))))))

    fiber-square : compGroupHom N.coefficient target-change
      ≡ compGroupHom source-change coefficient
    fiber-square = GroupHom≡ (funExt λ x →
      cong (E.coHomFun q (Iso.fun (Iso-EM-ΩEM+1 {G = ℤ/2} n)))
        (N.coefficient-is-base-fiber x)
        ∙ fiber-coordinate-square x)

  ordinary-map : E.coHom p (E.coHomGr q ℤ/2 (EM ℤ/2 m)) (typ B)
    → E.coHom p (E.coHomGr q ℤ/2 (EM ℤ/2 n)) (typ A)
  ordinary-map = Coefficient.map p coefficient (fst base)

  first-page-natural : (v : fst (S.P.page 0 p q))
    → Iso.fun (fst T.ordinary) (fst (N.map) v)
      ≡ ordinary-map (Iso.fun (fst S.ordinary) v)
  first-page-natural v = T.actual-coefficient-map (fst (N.map) v)
    ∙ cong T.Change.F.map (N.first-page-natural v)
    ∙ Coefficient.coefficient-square p (fst base) N.coefficient
        source-change target-change coefficient fiber-square
        (Iso.fun (fst S.Initial.ordinary) v)
    ∙ cong ordinary-map (sym (S.actual-coefficient-map v))
