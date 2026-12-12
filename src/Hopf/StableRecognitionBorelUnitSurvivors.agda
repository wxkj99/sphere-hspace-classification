{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUnitSurvivors where

-- The actual (0,0) unit and its actual retained cycles. Both neighbours
-- are outside the first quadrant at every finite page, independently
-- of any multiplicative spectral-sequence or recognition assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelGridZeros as Zeros
import Hopf.StableRecognitionBorelPageVanishing as Vanishing
import Hopf.StableRecognitionBorelConstantCoefficients as Constant
import Hopf.StableRecognitionBorelRetainedProducts as Products

module At (m : ℕ) (positive : 0 < m) (D : ℕ) where
  private
    B = EM∙ ℤ/2 (suc m)
    module P = Finite.At (typ B) (Path.At.Fiber B) D
    module V = Vanishing.At (typ B) (Path.At.Fiber B) D
    module Z = Zeros.Over Integral.ℤRing
    module F = First.PathFibration m positive D 0 0 zero-≤
    module Product = Products.Over Integral.ℤRing

  initial : fst (P.page 0 0 0)
  initial = Iso.inv (fst F.ordinary)
    (Constant.constant (typ B) (Constant.constant (EM ℤ/2 m) one2))

  initial-normalization : Iso.fun (fst F.ordinary) initial
    ≡ Constant.constant (typ B) (Constant.constant (EM ℤ/2 m) one2)
  initial-normalization = Iso.sec (fst F.ordinary) _

  private
    module Previous (r : ℕ) (pages : suc r ≤ guard D) = V.Survive r 0 0 pages zero-≤
      (Z.incoming-outside r (P.page r) 0 0 zero-<suc)
      (Z.outgoing-outside r (P.page r) 0 0 zero-<suc)

  to-initial : (r : ℕ) → r ≤ guard D → LinearIso (P.page r 0 0) (P.page 0 0 0)
  to-initial zero pages = identity (P.page 0 0 0)
  to-initial (suc r) pages = compose (Previous.to-previous r pages) (to-initial r (<-weaken pages))

  unit : (r : ℕ) → r ≤ guard D → fst (P.page r 0 0)
  unit r pages = fst (LinearIso.backward (to-initial r pages)) initial

  module Step (r : ℕ) (pages : suc r ≤ guard D) where
    private
      module S = Previous r pages
    module Actual = P.Step r 0 0 pages zero-≤
    module H = Homology Actual.Concrete.actual-window

    cycle : H.Cycles.H₁
    cycle = unit r (<-weaken pages) , S.W.down-zero (unit r (<-weaken pages))

    next : unit (suc r) pages
      ≡ fst (LinearIso.forward Actual.next-page-coordinates) (H.cycle-class cycle)
    next = S.actual-cycle-class (unit r (<-weaken pages))

    tree : Product.ProductTree Actual.Concrete.actual-window (P.page (suc r) 0 0)
      Actual.next-page-coordinates
    tree = Product.atom cycle (unit (suc r) pages) next
