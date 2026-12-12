{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetPages where

-- Actual M -> M+1 comparison at every derived page, now landing in
-- the actual unlooped high-offset page at (suc a,suc k).  The
-- differential square includes its explicit successor-coordinate map.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap; iterate-map)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadOffsetInitialCouple as Initial
import Hopf.StableRecognitionIndexedShift as Shift
import Hopf.StableRecognitionIndexedShiftIteration as ShiftIteration
import Hopf.StableRecognitionIndexedMapComposition as Composition
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  private
    module S = Pages.Sections B F M
    module T = Pages.Sections B F (suc M)
    module Init = Initial.Sections B F M

  page-map : (s : ℕ) → IndexedMap (S.page s) (Shift.shift (T.page s))
  page-map s = Composition.compose (iterate-map s Init.initial-map) (ShiftIteration.At.map T.initial s)

  page-equivalence : (s : ℕ) → Equivalences.IsEquivalence (page-map s)
  page-equivalence s = Composition.equivalence (iterate-map s Init.initial-map) (ShiftIteration.At.map T.initial s)
    (Equivalences.iterate-equivalence s Init.initial-map Init.initial-equivalence)
    (ShiftIteration.At.equivalence T.initial s)

  D-map : (s a k : ℕ) → LeftModuleHom (S.D s a k) (T.D s (suc a) (suc k))
  D-map s = IndexedMap.D-map (page-map s)

  E-map : (s a k : ℕ) → LeftModuleHom (S.E s a k) (T.E s (suc a) (suc k))
  E-map s = IndexedMap.E-map (page-map s)

  D-equivalence : (s a k : ℕ) → LeftModuleEquiv (S.D s a k) (T.D s (suc a) (suc k))
  fst (D-equivalence s a k) = fst (D-map s a k) , Equivalences.IsEquivalence.D (page-equivalence s) a k
  snd (D-equivalence s a k) = snd (D-map s a k)

  E-equivalence : (s a k : ℕ) → LeftModuleEquiv (S.E s a k) (T.E s (suc a) (suc k))
  fst (E-equivalence s a k) = fst (E-map s a k) , Equivalences.IsEquivalence.E (page-equivalence s) a k
  snd (E-equivalence s a k) = snd (E-map s a k)

  private
    module J (s k : ℕ) = Reindex (λ a → T.D s a (suc k)) (λ a → T.E s a k)
      (λ a → IndexedCouple.j (T.page s) a k)

  differential-square : (s a k : ℕ) (x : fst (S.E s a (suc k)))
    → fst (E-map s (suc (s + a)) k) (fst (S.differential s a k) x)
      ≡ fst (LinearIso.forward (path-iso (cong (λ a → T.E s a (suc k)) (cong suc (+-suc s a)))))
        (fst (T.differential s (suc a) (suc k)) (fst (E-map s a (suc k)) x))
  differential-square s a k x =
    IndexedMap.j-square (page-map s) (suc (s + a)) k (fst (IndexedCouple.k (S.page s) a (suc k)) x)
    ∙ cong (fst (IndexedCouple.j (Shift.shift (T.page s)) (suc (s + a)) k))
      (IndexedMap.k-square (page-map s) a (suc k) x)
    ∙ J.forward-natural s (suc k) (cong suc (+-suc s a))
      (fst (IndexedCouple.k (T.page s) (suc a) (suc (suc k))) (fst (E-map s a (suc k)) x))
