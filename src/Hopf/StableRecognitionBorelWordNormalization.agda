{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelWordNormalization where

-- The actual theta-induced surviving families start at the specified
-- dyadic fiber class and higher base class.  The source is the genuine
-- constant local-coefficient section; the bottom uses its specified H0
-- unit.  No choice of another initial class or survivor is made.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Gen; gdegree)
open import Hopf.StableRecognition using (generator)
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionWordPageMaps as Actual
import Hopf.StableRecognitionBorelWordTransgression as Word
import Hopf.StableRecognitionBorelUniversalPositive as Universal
import Hopf.StableRecognitionBorelUniversalUnits as UniversalUnits
import Hopf.StableRecognitionBorelMappedPositive as Mapped
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelPathFirstNatural as Natural
import Hopf.StableRecognitionBorelEMPositive as Fundamental
import Hopf.StableRecognitionBorelConstantCoefficients as Constant
import Hopf.StableRecognitionBorelUnitNormalization as Units

module At (m : ℕ) (positive : 0 < m) (s : ℕ) (x : Gen m) (D : ℕ)
  (bound : suc (pow2 s · gdegree x) ≤ D) where
  private
    module W = Word.At m positive s x D bound
    degree = W.degree
    pos = W.degree-positive
    canonical = Universal.canonical-positive degree pos
    B = typ W.Base
    source-total = Universal.source-total degree D bound
    target-total = UniversalUnits.target-total degree D bound
    module S = Natural.At degree m canonical positive W.theta D 0 degree source-total
    module T = Natural.At degree m canonical positive W.theta D (suc degree) 0 target-total
    module U = Units.At m positive B (suc degree)

  source-ordinary : fst (Mapped.page W.Base D 0 0 degree)
    → E.coHom 0 (E.coHomGr degree ℤ/2 (EM ℤ/2 m)) B
  source-ordinary = Iso.fun (fst (First.PathFibration.ordinary m positive D 0 degree source-total))

  target-ordinary : fst (Mapped.page W.Base D 0 (suc degree) 0)
    → E.coHom (suc degree) (E.coHomGr 0 ℤ/2 (EM ℤ/2 m)) B
  target-ordinary = Iso.fun (fst (First.PathFibration.ordinary m positive D (suc degree) 0 target-total))

  source-normalization : source-ordinary (W.source-family 0 zero-≤)
    ≡ Constant.constant B (Powers.Powers.dyadic (EM ℤ/2 m) s (gdegree x) (generator x))
  source-normalization =
    cong (λ (v : fst (Universal.page degree D 0 0 degree)) →
      source-ordinary (fst (W.page-map 0 0 degree) v))
      (UniversalUnits.source-at-zero degree D pos bound (Universal.source-initial degree D pos bound))
      ∙ S.first-page-natural (Universal.source-initial degree D pos bound)
      ∙ cong S.ordinary-map (Universal.source-initial-normalization degree D pos bound)
      ∙ cong (Constant.constant B) (Actual.At.actual-fiber-class m positive s x)

  target-unit-normalization : target-ordinary (W.target-family 0 zero-≤)
    ≡ Constant.insert (EM ℤ/2 m) B (suc degree) (Powers.Successor.higher-class m positive s x)
  target-unit-normalization =
    cong (λ (v : fst (Universal.page degree D 0 (suc degree) 0)) →
      target-ordinary (fst (W.page-map 0 (suc degree) 0) v))
      (UniversalUnits.target-at-zero degree D pos bound (Universal.target-initial degree D pos bound))
      ∙ T.first-page-natural (Universal.target-initial degree D pos bound)
      ∙ cong T.ordinary-map (UniversalUnits.target-initial-normalization degree D pos bound)
      ∙ Constant.unit-square (suc degree) (fst W.theta) T.coefficient
          (Constant.unit-pull T.actual-fiber-map) (Fundamental.fundamental (suc degree))
      ∙ cong (Constant.insert (EM ℤ/2 m) B (suc degree)) (Actual.At.actual-base-class m positive s x)

  target-normalization : U.normalize (target-ordinary (W.target-family 0 zero-≤))
    ≡ Powers.Successor.higher-class m positive s x
  target-normalization = cong U.normalize target-unit-normalization
    ∙ U.normalize-insert (Powers.Successor.higher-class m positive s x)
