{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingSmashCup where

-- The explicit SmashCup representative on mapping types, in the
-- library's native PlusBis degree. Its actual finite first adjoint,
-- evaluated at a fixed positive right cochain and decoded by the
-- selected EM coordinates, is the specified ordinary cup product.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀→Smash)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω^→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.SmashCup as External
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCupLooping as Looping
import Hopf.StableRecognitionMappingCupCoordinates as Coordinates
import Hopf.StableRecognitionPointedMappingLoops as Adjoint
import Hopf.StableRecognitionBorelTransposeEvaluation as Evaluate

module At (A : Type) (n m : ℕ) where
  X Y Z : Pointed₀
  X = Mapping.Mapping A n
  Y = Mapping.Mapping A m
  Z = Mapping.Mapping A (n +' m)

  private
    left : (a : A) → X →∙ EM∙ ℤ/2 n
    left a = (λ f → f a) , refl
    right : (a : A) → Y →∙ EM∙ ℤ/2 m
    right a = (λ f → f a) , refl
    module E (a : A) = External.External X Y n m (n +' m) refl (left a) (right a)

  smash : X ⋀∙ Y →∙ Z
  fst smash z a = E.representative a (⋀→Smash z)
  snd smash = refl

  value : (f : typ X) (g : typ Y) (a : A)
    → fst smash (inr (f , g)) a
      ≡ Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = n} {m = m} (f a) (g a)
  value f g a = substRefl {B = EM ℤ/2} _

module Right (A : Type) (m : ℕ) (c : A → EM ℤ/2 (suc m)) where
  private
    module C = Coordinates.At A m c
    module R = Looping.At.Right A m c
    module S (q : ℕ) = At A q (suc m)
    module E (q : ℕ) = Evaluate.Smash (S.X q) (S.Y q) (S.Z q) (S.smash q)
    module M (q : ℕ) = Adjoint.Smash (S.X q) (S.Y q) (S.Z q) (S.smash q)

  opaque
    fixed-right : (q : ℕ) → E.fixed-right q c ≡ R.cup q
    fixed-right q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (q +' suc m)))
      (funExt λ f → funExt λ a → S.value q f c a)

    first-adjoint : (k q : ℕ)
      → Evaluate.evaluate (S.Y q) ((Ω^ k) (S.Z q)) c ∘∙ M.adjoint q k
        ≡ Ω^→ k (R.cup q)
    first-adjoint k q = E.adjoint q k c ∙ cong (Ω^→ k) (fixed-right q)

  -- This shape retains the SAME terminal high cochain degree. It is
  -- independent of the further arithmetic rewrite used by the selected
  -- coefficient decoder in MappingCupCoordinates.
  target-terminal : (k q : ℕ)
    → R.Finite.T.Raised k q ≡ (Ω^ k) (R.Target (Mapping.height k q))
  target-terminal zero q = refl
  target-terminal (suc k) q = cong Ω (target-terminal k (suc q))

  lifted-terminal : (k q : ℕ)
    → PathP (λ i → C.source-shape k q i →∙ target-terminal k q i)
      (R.lifted k q) (Ω^→ k (R.cup (Mapping.height k q)))
  lifted-terminal zero q = refl
  lifted-terminal (suc k) q i = Ω^→ 1 (lifted-terminal k (suc q) i)

  -- The actual implemented first adjoint, with only the displayed
  -- finite type transports. It is not defined to be the decoded cup.
  adjoint-map : (k q : ℕ) → R.Finite.S.Raised k q →∙ R.Finite.T.Raised k q
  adjoint-map k q = subst2 _→∙_ (sym (C.source-shape k q)) (sym (target-terminal k q))
    (Evaluate.evaluate (S.Y (Mapping.height k q)) ((Ω^ k) (S.Z (Mapping.height k q))) c
      ∘∙ M.adjoint (Mapping.height k q) k)

  opaque
    adjoint-is-lifted : (k q : ℕ) → adjoint-map k q ≡ R.lifted k q
    adjoint-is-lifted k q =
      cong (subst2 _→∙_ (sym (C.source-shape k q)) (sym (target-terminal k q)))
        (first-adjoint k (Mapping.height k q))
      ∙ fromPathP (λ i → lifted-terminal k q (~ i))

    decode-adjoint : (k q : ℕ)
      → C.target-decode k q ∘∙ adjoint-map k q ≡ R.cup q ∘∙ C.source-decode k q
    decode-adjoint k q = cong (C.target-decode k q ∘∙_) (adjoint-is-lifted k q)
      ∙ C.decode-natural k q

  coefficient-cup : (k q : ℕ) (x : ST.∥ typ (R.Finite.S.Raised k q) ∥₂)
    → ST.map (fst (C.target-decode k q)) (ST.map (fst (adjoint-map k q)) x)
      ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = suc m}
        (ST.map (fst (C.source-decode k q)) x) ST.∣ c ∣₂
  coefficient-cup k q x =
    cong (λ h → ST.map (fst (C.target-decode k q)) (ST.map (fst h) x))
      (adjoint-is-lifted k q)
    ∙ C.coefficient-cup k q x
