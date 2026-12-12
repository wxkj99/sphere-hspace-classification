{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionCohomologyFiniteProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM-pres+ₖ)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionEMFiniteProducts as EMProduct
import Hopf.StableRecognitionFiniteProducts as Finite

module At (A : Type) (N : ℕ) (C : Fin N → AbGroup ℓ-zero) (p : ℕ) where
  module P = EMProduct.At N C

  Cochains : Type
  Cochains = (i : Fin N) → A → EM (C i) p

  cochainsIso : Iso (A → EM P.Product p) Cochains
  cochainsIso = compIso
    (equivToIso (equivΠCod (λ (_ : A) → fst (P.equivalence p)))) transpose
    where
    transpose : Iso (A → (i : Fin N) → EM (C i) p) Cochains
    Iso.fun transpose f i a = f a i
    Iso.inv transpose f a i = f i a
    Iso.sec transpose f = refl
    Iso.ret transpose f = refl

  coordinateIso : Iso (E.coHom p P.Product A)
    ((i : Fin N) → E.coHom p (C i) A)
  coordinateIso = compIso (ST.setTruncIso cochainsIso)
    (Finite.finite-truncation N (λ i → A → EM (C i) p))

  -- The chosen coordinate maps are the actual maps induced by the
  -- coefficient projections, with no choice of cocycle representatives.
  coordinates : E.coHom p P.Product A → (i : Fin N) → E.coHom p (C i) A
  coordinates x i = ST.map (λ f a → inducedFun-EM (P.projection i) p (f a)) x

  coordinate-formula : (x : E.coHom p P.Product A)
    → Iso.fun coordinateIso x ≡ coordinates x
  coordinate-formula = ST.elim
    (λ _ → isProp→isSet ((isSetΠ λ _ → ST.squash₂) _ _))
    (λ f → funExt λ i → Finite.finite-truncation-unit N
      (λ j → A → EM (C j) p) (Iso.fun cochainsIso f) i)

  coordinates-isEquiv : isEquiv coordinates
  coordinates-isEquiv = subst isEquiv (funExt coordinate-formula)
    (isoToIsEquiv coordinateIso)

  coordinateGroupIso : AbGroupIso (E.coHomGr p P.Product A)
    (ΠAbGroup (λ i → E.coHomGr p (C i) A))
  fst coordinateGroupIso = equivToIso (coordinates , coordinates-isEquiv)
  snd coordinateGroupIso = makeIsGroupHom
    (ST.elim2 (λ _ _ → isProp→isSet ((isSetΠ λ _ → ST.squash₂) _ _))
      (λ f g → funExt λ i → cong ST.∣_∣₂
        (funExt λ a → inducedFun-EM-pres+ₖ (P.projection i) p (f a) (g a))))

module Natural (A B : Type) (f : B → A) (N : ℕ)
  (C : Fin N → AbGroup ℓ-zero) (p : ℕ) where
  module S = At A N C p
  module T = At B N C p

  coordinates-natural : (x : E.coHom p S.P.Product A) (i : Fin N)
    → T.coordinates (E.coHomFun p f x) i ≡ E.coHomFun p f (S.coordinates x i)
  coordinates-natural = ST.elim
    (λ _ → isSetΠ λ _ → ST.isSetPathImplicit) (λ _ _ → refl)

