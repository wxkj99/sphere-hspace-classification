{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualWords where

-- Actual factor-by-factor data for the precise finite Borel pool.
-- The factor enumeration, the original J-index, the due-page index,
-- and the named target generator are all the previously fixed ones.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module using (LeftModuleHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H)
open import Hopf.StableRecognition using (K; generator)
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualBasis as Basis
import Hopf.StableRecognitionBorelWordTransgression as Word
import Hopf.StableRecognitionBorelWordNormalization as Normal
import Hopf.StableRecognitionBorelMappedRetention as Retained
import Hopf.StableRecognitionBorelMappedPositive as Mapped
import Hopf.StableRecognitionBorelUnitNormalization as Units
import Hopf.StableRecognitionBorelConstantCoefficients as Constant
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionCohomologyTotal as Total

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    module P = Pool.At m positive Q
    module T = Total.On (K (suc m))

  Index : Type
  Index = P.Index

  Base : Pointed₀
  Base = EM∙ ℤ/2 (suc m)

  weight : Index → ℕ
  weight = P.fiber-weight

  due : Index → ℕ
  due = P.offset

  due-position : (a : Index) → due a ≡ predℕ (weight a)
  due-position a = cong predℕ (P.offset-weight a)

  module Factor (a : Index) where
    private
      index = P.dyadic-index a
      s = fst (fst index)
      x = snd (fst index)
      bound = snd index
      module W = Word.At m positive s x (suc Q) bound
      module N = Normal.At m positive s x (suc Q) bound
      module U = Units.At m positive (typ Base) (suc (weight a))

    theta : Base →∙ EM∙ ℤ/2 (suc (weight a))
    theta = W.theta

    source-family : (r : ℕ) → r ≤ predℕ (weight a)
      → fst (Mapped.page Base (suc Q) r 0 (weight a))
    source-family = W.source-family

    target-family : (r : ℕ) → r ≤ predℕ (weight a)
      → fst (Mapped.page Base (suc Q) r (suc (weight a)) 0)
    target-family = W.target-family

    pool-source-family : (r : ℕ) → r ≤ due a
      → fst (Mapped.page Base (suc Q) r 0 (weight a))
    pool-source-family r pages = source-family r (subst (r ≤_) (due-position a) pages)

    pool-target-family : (r : ℕ) → r ≤ due a
      → fst (Mapped.page Base (suc Q) r (suc (weight a)) 0)
    pool-target-family r pages = target-family r (subst (r ≤_) (due-position a) pages)

    source : fst (Mapped.page Base (suc Q) (predℕ (weight a)) 0 (weight a))
    source = W.source

    target : fst (Mapped.page Base (suc Q) (predℕ (weight a)) (suc (weight a)) 0)
    target = W.target

    differential : LeftModuleHom
      (Mapped.page Base (suc Q) (predℕ (weight a)) 0 (weight a))
      (Mapped.page Base (suc Q) (predℕ (weight a)) (suc (weight a)) 0)
    differential = W.differential

    transgression : fst differential source ≡ target
    transgression = W.transgression

    source-ordinary : fst (Mapped.page Base (suc Q) 0 0 (weight a))
      → E.coHom 0 (E.coHomGr (weight a) ℤ/2 (K m)) (typ Base)
    source-ordinary = N.source-ordinary

    target-ordinary : fst (Mapped.page Base (suc Q) 0 (suc (weight a)) 0)
      → E.coHom (suc (weight a)) (E.coHomGr 0 ℤ/2 (K m)) (typ Base)
    target-ordinary = N.target-ordinary

    normalize-target : E.coHom (suc (weight a)) (E.coHomGr 0 ℤ/2 (K m)) (typ Base)
      → H (suc (weight a)) (K (suc m))
    normalize-target = U.normalize

    source-dyadic : source-ordinary (source-family 0 zero-≤)
      ≡ Constant.constant (typ Base) (Powers.Powers.dyadic (K m) s _ (generator x))
    source-dyadic = N.source-normalization

    -- This is an equality in the original cohomology type, including
    -- the exact degree transport from the target generator's degree.
    generator-value : subst (λ d → H d (K (suc m))) (P.target-weight a) (generator (fst a))
      ≡ Powers.Successor.higher-class m positive s x
    generator-value = T.injective
      (T.embed-cast (P.target-weight a) (generator (fst a))
        ∙ sym (Basis.At.y-generator m positive Q a))

    target-generator : normalize-target (target-ordinary (target-family 0 zero-≤))
      ≡ subst (λ d → H d (K (suc m))) (P.target-weight a) (generator (fst a))
    target-generator = N.target-normalization ∙ sym generator-value

    -- The concrete precritical cycle/quotient data use this very same
    -- theta and hence these very same source/target families.
    module Survival = Retained.At (weight a) (suc Q) W.degree-positive bound Base theta
