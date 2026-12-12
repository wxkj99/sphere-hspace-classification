{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPathInitialPure where

-- The same fixed-offset finite product, now in the ORIGINAL path
-- fibration coordinates with coefficient H*(K_m;F₂).  Both inputs
-- are lifted through the specified EM-to-loop cohomology Iso; its
-- genuine cochain cup naturality supplies the output coefficient.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (offset; guard)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelFiniteInitialPure as Finite
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion
import Hopf.StableRecognitionBorelPureInsertionEquivalence as Change
import Hopf.StableRecognitionBorelEMLowDegree as Low

module At (m : ℕ) (positive : 0 < m) (D p q s r : ℕ)
  (total : (p + s) + (q + r) ≤ guard D) where
  private
    module Z = First.PathFibration m positive D (p + s) (q + r) total
    module F = Finite.At Z.B Z.F.Fiber Z.simply-connected D p q s r total
    module X = First.PathFibration m positive D p q F.left-bound
    module Y = First.PathFibration m positive D s r F.right-bound
    module I = Insertion.On (typ Z.B) (Low.K m)
    module C = Change.At (typ Z.B) (Z.F.Fiber (pt Z.B)) (Low.K m)
      (Iso-EM-ΩEM+1 {G = ℤ/2} m)

  left-bound = F.left-bound
  right-bound = F.right-bound
  product = F.product
  left-ordinary = X.ordinary
  right-ordinary = Y.ordinary
  target-ordinary = Z.ordinary

  opaque
    formula : (c : Cohomology.coHom q ℤ/2 (Low.K m))
      (d : Cohomology.coHom r ℤ/2 (Low.K m))
      (x : fst (X.P.page 0 p q)) (y : fst (Y.P.page 0 s r))
      (u : Cohomology.coHom p ℤ/2 (typ Z.B))
      (v : Cohomology.coHom s ℤ/2 (typ Z.B))
      → Iso.fun (fst left-ordinary) x ≡ I.insert p q c u
      → Iso.fun (fst right-ordinary) y ≡ I.insert s r d v
      → Iso.fun (fst target-ordinary) (Bilinear.value product x y)
        ≡ I.insert (p + s) (q + r) (I.fiber-cup q r c d) (I.base-cup p s u v)
    formula c d x y u v left-pure right-pure =
      Z.actual-coefficient-map (Bilinear.value product x y)
      ∙ cong Z.Change.F.map
        (F.formula (C.preimage q c) (C.preimage r d) x y u v
          (isoFunInjective X.Change.changeIso _ _
            (sym (X.actual-coefficient-map x) ∙ left-pure ∙ sym (C.insertion p q c u)))
          (isoFunInjective Y.Change.changeIso _ _
            (sym (Y.actual-coefficient-map y) ∙ right-pure ∙ sym (C.insertion s r d v))))
      ∙ C.product-insertion p s q r c d u v
