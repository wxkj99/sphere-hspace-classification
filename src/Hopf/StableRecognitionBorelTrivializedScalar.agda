{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelTrivializedScalar where

-- Pure coefficient sections are normalized by the SAME actual
-- coefficient paths used by FirstPageOrdinary.  No choice of a path in
-- the base, coefficient basis, or alternative trivialization is made.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substSubst⁻)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM; inducedFun-EM-comp)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionLocalTrivializationNaturality as Natural
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCoefficientMaps as Maps

module At (B : Pointed₀) (connected : isConnected 3 (typ B))
  (C : typ B → AbGroup ℓ-zero) (two : (b : typ B) → Two.ExponentTwo (C b)) where
  private
    module T = Trivialization.Trivialize B connected C
    module L = Local.At (typ B) C

  module Section (c : (b : typ B) → fst (C b)) (value : fst (C (pt B)))
    (normal : (b : typ B) → subst fst (T.P.coefficient-path b) (c b) ≡ value) where
    coefficient : (b : typ B) → AbGroupHom ℤ/2 (C b)
    coefficient b = Scalars.At.scalar (C b) (two b) (c b)

    private
      module I = LocalNatural.FamilyMap (typ B) (typ B) (λ _ → ℤ/2) C (λ b → b) coefficient
      target = Scalars.At.scalar (C (pt B)) (two (pt B)) value

      hom-square : (b : typ B)
        → compGroupHom (coefficient b) (Natural.transport-hom (T.P.coefficient-path b)) ≡ target
      hom-square b = Scalars.scalar-natural (C b) (C (pt B)) (two b) (two (pt B))
          (Natural.transport-hom (T.P.coefficient-path b)) (c b)
        ∙ cong (Scalars.At.scalar (C (pt B)) (two (pt B))) (normal b)

      cochain-square : (b : typ B) (p : ℕ) (x : EM ℤ/2 p)
        → subst (λ G → EM G p) (T.P.coefficient-path b) (inducedFun-EM (coefficient b) p x)
          ≡ inducedFun-EM target p x
      cochain-square b p x = sym (Natural.transport-EM (T.P.coefficient-path b) p
          (inducedFun-EM (coefficient b) p x))
        ∙ sym (inducedFun-EM-comp (coefficient b)
            (Natural.transport-hom (T.P.coefficient-path b)) p x)
        ∙ cong (λ f → inducedFun-EM f p x) (hom-square b)

    insertion : (p : ℕ) → Cohomology.coHom p ℤ/2 (typ B) → L.H p
    insertion p = fst (I.cohomology p)

    ordinary-insertion : (p : ℕ) → Cohomology.coHom p ℤ/2 (typ B)
      → Cohomology.coHom p (C (pt B)) (typ B)
    ordinary-insertion p = Maps.At.map (typ B) p target

    opaque
      normalization : (p : ℕ) (x : Cohomology.coHom p ℤ/2 (typ B))
        → Iso.fun (fst (T.cohomology p)) (insertion p x) ≡ ordinary-insertion p x
      normalization p = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ x → cong ST.∣_∣₂ (funExt λ b → cochain-square b p (x b)))

      inverse-normalization : (p : ℕ) (x : Cohomology.coHom p ℤ/2 (typ B))
        → insertion p x ≡ Iso.inv (fst (T.cohomology p)) (ordinary-insertion p x)
      inverse-normalization p x = sym (Iso.ret (fst (T.cohomology p)) (insertion p x))
        ∙ cong (Iso.inv (fst (T.cohomology p))) (normalization p x)

  module Lifted (value : fst (C (pt B))) where
    element : (b : typ B) → fst (C b)
    element b = subst fst (sym (T.P.coefficient-path b)) value

    normal : (b : typ B) → subst fst (T.P.coefficient-path b) (element b) ≡ value
    normal b = substSubst⁻ fst (T.P.coefficient-path b) value

    private
      module Result = Section element value normal
    open Result public using (coefficient; insertion; ordinary-insertion; normalization; inverse-normalization)
