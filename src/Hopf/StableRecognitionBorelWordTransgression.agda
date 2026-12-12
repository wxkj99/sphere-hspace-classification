{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelWordTransgression where

-- Every dyadic word uses the original theta and its original derived
-- page map.  Its actual due-page classes and differential are obtained
-- by applying that map to the named universal fundamental survivors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; predℕ; _·_; ·-identityˡ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module using (LeftModuleHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.StableRecognitionIndices using (Gen; gdegree)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (offset)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionPointedWords as Words
import Hopf.StableRecognitionWordPageMaps as WordMaps
import Hopf.StableRecognitionBorelUniversalPositive as Universal
import Hopf.StableRecognitionBorelMappedPositive as Mapped

module At (m : ℕ) (positive : 0 < m) (s : ℕ) (x : Gen m) (D : ℕ)
  (bound : suc (pow2 s · gdegree x) ≤ D) where
  degree : ℕ
  degree = pow2 s · gdegree x

  degree-positive : 0 < degree
  degree-positive = <≤-trans (<≤-trans positive ≤SumLeft)
    (subst (_≤ degree) (·-identityˡ (gdegree x)) (≤-·ʳ {k = gdegree x} (pow2-positive s)))

  Base : Pointed₀
  Base = EM∙ ℤ/2 (suc m)

  theta : Base →∙ EM∙ ℤ/2 (suc degree)
  theta = Words.Successor.theta m positive s x

  page-map : (r p q : ℕ) → LeftModuleHom (Universal.page degree D r p q) (Mapped.page Base D r p q)
  page-map = Mapped.map degree D Base theta

  original-page-map : (r p q : ℕ) (v : fst (Universal.page degree D r p q))
    → fst (page-map r p q) v ≡ fst (WordMaps.At.Pages.E-map m positive s x (offset D) r
        (Coordinates.stage-index D r p q) (Coordinates.loop-index D r p q)) v
  original-page-map r p q v = refl

  source : fst (Mapped.page Base D (predℕ degree) 0 degree)
  source = Mapped.source degree D degree-positive bound Base theta

  target : fst (Mapped.page Base D (predℕ degree) (suc degree) 0)
  target = Mapped.target degree D degree-positive bound Base theta

  differential : LeftModuleHom (Mapped.page Base D (predℕ degree) 0 degree)
    (Mapped.page Base D (predℕ degree) (suc degree) 0)
  differential = Mapped.differential degree D degree-positive bound Base theta

  transgression : fst differential source ≡ target
  transgression = Mapped.transgression degree D degree-positive bound Base theta

  source-family : (r : ℕ) → r ≤ predℕ degree → fst (Mapped.page Base D r 0 degree)
  source-family = Mapped.source-family degree D degree-positive bound Base theta

  target-family : (r : ℕ) → r ≤ predℕ degree → fst (Mapped.page Base D r (suc degree) 0)
  target-family = Mapped.target-family degree D degree-positive bound Base theta

  source-family-critical : source-family (predℕ degree) ≤-refl ≡ source
  source-family-critical = Mapped.source-family-critical degree D degree-positive bound Base theta

  target-family-critical : target-family (predℕ degree) ≤-refl ≡ target
  target-family-critical = Mapped.target-family-critical degree D degree-positive bound Base theta

  -- There is no additional chosen survivor in these definitions.
  source-is-original-word-map : (r : ℕ) (pages : r ≤ predℕ degree)
    → source-family r pages ≡
      fst (WordMaps.At.Pages.E-map m positive s x (offset D) r
        (Coordinates.stage-index D r 0 degree) (Coordinates.loop-index D r 0 degree))
        (fst (LinearIso.backward (Universal.source-to-initial degree D degree-positive bound r pages))
          (Universal.source-initial degree D degree-positive bound))
  source-is-original-word-map r pages = refl
