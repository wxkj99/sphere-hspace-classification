{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPureInsertionCalculus where

-- The actual scalar coefficient insertion, with explicit transport in
-- both ordinary degrees and naturality under a genuine coefficient
-- homomorphism.  The products below use ordinary Nat addition, matching
-- the physical page indices and the named finite term evaluation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Field
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCoefficientMaps as Maps

module On (B F : Type) where
  private module Double = Two.At ℤ/2 Field.field-double

  coefficient : ℕ → AbGroup ℓ-zero
  coefficient q = Cohomology.coHomGr q ℤ/2 F

  double : (q : ℕ) → Two.ExponentTwo (coefficient q)
  double q = Double.cohomology-double F q

  scalar : (q : ℕ) → Cohomology.coHom q ℤ/2 F → AbGroupHom ℤ/2 (coefficient q)
  scalar q = Scalars.At.scalar (coefficient q) (double q)

  insert : (p q : ℕ) → Cohomology.coHom q ℤ/2 F → Cohomology.coHom p ℤ/2 B
    → Cohomology.coHom p (coefficient q) B
  insert p q c = Maps.At.map B p (scalar q c)

  cast : {p q p' q' : ℕ} → p ≡ p' → q ≡ q'
    → Cohomology.coHom p (coefficient q) B → Cohomology.coHom p' (coefficient q') B
  cast ep eq = transport (λ i → Cohomology.coHom (ep i) (coefficient (eq i)) B)

  cast-insert : {p q p' q' : ℕ} (ep : p ≡ p') (eq : q ≡ q')
    (c : Cohomology.coHom q ℤ/2 F) (u : Cohomology.coHom p ℤ/2 B)
    → cast ep eq (insert p q c u)
      ≡ insert p' q' (subst (λ d → Cohomology.coHom d ℤ/2 F) eq c)
        (subst (λ d → Cohomology.coHom d ℤ/2 B) ep u)
  cast-insert ep eq c u = fromPathP λ i → insert (ep i) (eq i)
    (subst-filler (λ d → Cohomology.coHom d ℤ/2 F) eq c i)
    (subst-filler (λ d → Cohomology.coHom d ℤ/2 B) ep u i)

  base-cup : (p s : ℕ) → Cohomology.coHom p ℤ/2 B → Cohomology.coHom s ℤ/2 B
    → Cohomology.coHom (p + s) ℤ/2 B
  base-cup p s u v = subst (λ d → Cohomology.coHom d ℤ/2 B) (+'≡+ p s)
    (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)

  fiber-cup : (q r : ℕ) → Cohomology.coHom q ℤ/2 F → Cohomology.coHom r ℤ/2 F
    → Cohomology.coHom (q + r) ℤ/2 F
  fiber-cup q r c d = subst (λ n → Cohomology.coHom n ℤ/2 F) (+'≡+ q r)
    (Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r} c d)

  cup-cast : (p s q r : ℕ) (c : Cohomology.coHom q ℤ/2 F)
    (d : Cohomology.coHom r ℤ/2 F)
    (u : Cohomology.coHom p ℤ/2 B) (v : Cohomology.coHom s ℤ/2 B)
    → cast (+'≡+ p s) (+'≡+ q r)
        (insert (p +' s) (q +' r)
          (Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r} c d)
          (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v))
      ≡ insert (p + s) (q + r) (fiber-cup q r c d) (base-cup p s u v)
  cup-cast p s q r c d u v = cast-insert (+'≡+ p s) (+'≡+ q r) _ _

module Change (B F F' : Type) (q : ℕ)
  (φ : AbGroupHom (Cohomology.coHomGr q ℤ/2 F) (Cohomology.coHomGr q ℤ/2 F')) where
  private
    module S = On B F
    module T = On B F'

  natural : (p : ℕ) (c : Cohomology.coHom q ℤ/2 F) (u : Cohomology.coHom p ℤ/2 B)
    → Maps.At.map B p φ (S.insert p q c u) ≡ T.insert p q (fst φ c) u
  natural p c u = sym (Maps.At.composition B p (S.scalar q c) φ u)
    ∙ cong (λ f → Maps.At.map B p f u)
      (Scalars.scalar-natural (S.coefficient q) (T.coefficient q) (S.double q) (T.double q) φ c)
