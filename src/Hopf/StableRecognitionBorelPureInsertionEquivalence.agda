{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPureInsertionEquivalence where

-- Pure insertions and actual fiber cups under the cohomology
-- equivalence induced by a SPECIFIED equivalence of fiber spaces.
-- In particular this applies to the original EM-to-loop Iso; an
-- arbitrary coefficient group equivalence is not assumed multiplicative.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup using (AbGroupEquiv; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionBorelCoefficientMaps as Maps
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

module At (B F F' : Type) (fiber : Iso F' F) where
  private
    module S = Insertion.On B F
    module T = Insertion.On B F'

  coefficients : (q : ℕ) → AbGroupEquiv (S.coefficient q) (T.coefficient q)
  coefficients q = Cohomology.coHomEquiv {G = ℤ/2} q fiber

  forward : (q : ℕ) → AbGroupHom (S.coefficient q) (T.coefficient q)
  forward q = GroupEquiv→GroupHom (coefficients q)

  preimage : (q : ℕ) → Cohomology.coHom q ℤ/2 F' → Cohomology.coHom q ℤ/2 F
  preimage q = invEq (fst (coefficients q))

  preimage-section : (q : ℕ) (c : Cohomology.coHom q ℤ/2 F') → fst (forward q) (preimage q c) ≡ c
  preimage-section q = secEq (fst (coefficients q))

  insertion : (p q : ℕ) (c : Cohomology.coHom q ℤ/2 F')
    (u : Cohomology.coHom p ℤ/2 B)
    → Maps.At.map B p (forward q) (S.insert p q (preimage q c) u) ≡ T.insert p q c u
  insertion p q c u = Insertion.Change.natural B F F' q (forward q) p (preimage q c) u
    ∙ cong (λ z → T.insert p q z u) (preimage-section q c)

  private
    pull-cast : {q r : ℕ} (path : q ≡ r) (c : Cohomology.coHom q ℤ/2 F)
      → fst (forward r) (subst (λ d → Cohomology.coHom d ℤ/2 F) path c)
        ≡ subst (λ d → Cohomology.coHom d ℤ/2 F') path (fst (forward q) c)
    pull-cast path c = sym (fromPathP λ i → fst (forward (path i))
      (subst-filler (λ d → Cohomology.coHom d ℤ/2 F) path c i))

    pull-cup : (q r : ℕ) (c : Cohomology.coHom q ℤ/2 F) (d : Cohomology.coHom r ℤ/2 F)
      → fst (forward (q +' r)) (Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r} c d)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r} (fst (forward q) c) (fst (forward r) d)
    pull-cup q r = ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ _ _ → refl)

  cup : (q r : ℕ) (c : Cohomology.coHom q ℤ/2 F') (d : Cohomology.coHom r ℤ/2 F')
    → fst (forward (q + r)) (S.fiber-cup q r (preimage q c) (preimage r d)) ≡ T.fiber-cup q r c d
  cup q r c d = pull-cast (+'≡+ q r) _
    ∙ cong (subst (λ n → Cohomology.coHom n ℤ/2 F') (+'≡+ q r))
      (pull-cup q r (preimage q c) (preimage r d))
    ∙ cong₂ (T.fiber-cup q r) (preimage-section q c) (preimage-section r d)

  product-insertion : (p s q r : ℕ) (c : Cohomology.coHom q ℤ/2 F')
    (d : Cohomology.coHom r ℤ/2 F')
    (u : Cohomology.coHom p ℤ/2 B) (v : Cohomology.coHom s ℤ/2 B)
    → Maps.At.map B (p + s) (forward (q + r))
        (S.insert (p + s) (q + r) (S.fiber-cup q r (preimage q c) (preimage r d)) (S.base-cup p s u v))
      ≡ T.insert (p + s) (q + r) (T.fiber-cup q r c d) (T.base-cup p s u v)
  product-insertion p s q r c d u v =
    Insertion.Change.natural B F F' (q + r) (forward (q + r)) (p + s) _ _
    ∙ cong (λ z → T.insert (p + s) (q + r) z (T.base-cup p s u v)) (cup q r c d)
