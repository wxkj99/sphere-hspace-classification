{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteCoefficientCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.AbGroup
  using (AbGroup; AbGroupHom; AbGroupEquiv; AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM-pres+ₖ; inducedFun-EM-comp; Iso→EMIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionCohomologyFiniteProducts as Product

module CoefficientMap (A : Type) (p : ℕ)
  {G H : AbGroup ℓ-zero} (f : AbGroupHom G H) where

  map : E.coHom p G A → E.coHom p H A
  map = ST.map (λ u a → inducedFun-EM f p (u a))

  hom : AbGroupHom (E.coHomGr p G A) (E.coHomGr p H A)
  fst hom = map
  snd hom = makeIsGroupHom (ST.elim2
    (λ _ _ → isProp→isSet (ST.squash₂ _ _))
    (λ u v → cong ST.∣_∣₂ (funExt λ a → inducedFun-EM-pres+ₖ f p (u a) (v a))))

module Change (A : Type) (p : ℕ) (G H : AbGroup ℓ-zero)
  (e : AbGroupEquiv G H) where
  module F = CoefficientMap A p (GroupEquiv→GroupHom e)

  changeIso : Iso (E.coHom p G A) (E.coHom p H A)
  changeIso = ST.setTruncIso (equivToIso
    (equivΠCod (λ (_ : A) → isoToEquiv (Iso→EMIso e p))))

  changeGroupIso : AbGroupIso (E.coHomGr p G A) (E.coHomGr p H A)
  fst changeGroupIso = changeIso
  snd changeGroupIso = snd F.hom

-- A supplied coefficient equivalence is used through its specified
-- coordinate homomorphisms.  This statement does not assume that the
-- base cohomology has a finite basis or choose cocycle representatives.
module At (A : Type) (p : ℕ) (G : AbGroup ℓ-zero)
  (N : ℕ) (C : Fin N → AbGroup ℓ-zero)
  (e : AbGroupEquiv G (ΠAbGroup C)) where
  module P = Product.At A N C p
  module F = Change A p G (ΠAbGroup C) e

  projection : (i : Fin N) → AbGroupHom G (C i)
  projection i = compGroupHom (GroupEquiv→GroupHom e) (P.P.projection i)

  coordinateIso : Iso (E.coHom p G A) ((i : Fin N) → E.coHom p (C i) A)
  coordinateIso = compIso F.changeIso (fst P.coordinateGroupIso)

  coordinates : E.coHom p G A → (i : Fin N) → E.coHom p (C i) A
  coordinates x i = CoefficientMap.map A p (projection i) x

  coordinate-formula : (x : E.coHom p G A)
    → Iso.fun coordinateIso x ≡ coordinates x
  coordinate-formula = ST.elim
    (λ _ → isProp→isSet ((isSetΠ λ _ → ST.squash₂) _ _))
    (λ u → funExt λ i → cong ST.∣_∣₂
      (funExt λ a → sym (inducedFun-EM-comp
        (GroupEquiv→GroupHom e) (P.P.projection i) p (u a))))

  coordinates-isEquiv : isEquiv coordinates
  coordinates-isEquiv = subst isEquiv (funExt coordinate-formula)
    (isoToIsEquiv coordinateIso)

  coordinateGroupIso : AbGroupIso (E.coHomGr p G A)
    (ΠAbGroup (λ i → E.coHomGr p (C i) A))
  fst coordinateGroupIso = equivToIso (coordinates , coordinates-isEquiv)
  snd coordinateGroupIso = makeIsGroupHom (λ x y → funExt λ i →
    IsGroupHom.pres·
      (snd (CoefficientMap.hom A p (projection i))) x y)

module Natural (A B : Type) (f : B → A) (p : ℕ)
  (G : AbGroup ℓ-zero) (N : ℕ) (C : Fin N → AbGroup ℓ-zero)
  (e : AbGroupEquiv G (ΠAbGroup C)) where
  module S = At A p G N C e
  module T = At B p G N C e

  coordinates-natural : (x : E.coHom p G A) (i : Fin N)
    → T.coordinates (E.coHomFun p f x) i ≡ E.coHomFun p f (S.coordinates x i)
  coordinates-natural = ST.elim
    (λ _ → isSetΠ λ _ → ST.isSetPathImplicit) (λ _ _ → refl)
