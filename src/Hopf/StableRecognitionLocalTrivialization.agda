{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionLocalTrivialization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup
  using (AbGroup; AbGroupStr; AbGroup→Group; AbGroupEquiv; AbGroupIso; AbGroupPath)
open import Cubical.Algebra.Group.MorphismProperties
  using (isPropIsGroupHom; makeIsGroupHom; compGroupIso)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionLocalCohomology as Local

abelian-groups-groupoid : isGroupoid (AbGroup ℓ-zero)
abelian-groups-groupoid G H = isOfHLevelRespectEquiv 2 (AbGroupPath G H)
  (isSetΣ (isOfHLevel≃ 2 (AbGroupStr.is-set (snd G)) (AbGroupStr.is-set (snd H)))
    (λ _ → isProp→isSet (isPropIsGroupHom (AbGroup→Group G) (AbGroup→Group H))))

-- Simply connected means contractible 1-truncation, h-level 3 in this
-- library.  The coefficient family takes values in the actual groupoid
-- of abelian groups, so it factors through that truncation.
module Family (B : Pointed₀) (connected : isConnected 3 (typ B))
  (C : typ B → AbGroup ℓ-zero) where

  through-truncation : Tr.∥ typ B ∥ 3 → AbGroup ℓ-zero
  through-truncation = Tr.rec abelian-groups-groupoid C

  coefficient-path : (b : typ B) → C b ≡ C (pt B)
  coefficient-path b = cong through-truncation
    (isContr→isProp connected Tr.∣ b ∣ₕ Tr.∣ pt B ∣ₕ)

  coefficient-path-point : coefficient-path (pt B) ≡ refl
  coefficient-path-point = cong (cong through-truncation)
    (isProp→isSet (isContr→isProp connected) _ _
      (isContr→isProp connected Tr.∣ pt B ∣ₕ Tr.∣ pt B ∣ₕ) refl)

  family-path : C ≡ (λ _ → C (pt B))
  family-path = funExt coefficient-path

-- Changing coefficients along specified paths, retaining the actual
-- pointwise EM transports and their addition laws.
transport-add : {C D : AbGroup ℓ-zero} (p : C ≡ D) (q : ℕ)
  (x y : EM C q)
  → subst (λ G → EM G q) p (_+ₖ_ {G = C} {n = q} x y)
    ≡ _+ₖ_ {G = D} {n = q}
      (subst (λ G → EM G q) p x) (subst (λ G → EM G q) p y)
transport-add {C} = J
  (λ D p → (q : ℕ) (x y : EM C q) →
    subst (λ G → EM G q) p (_+ₖ_ {G = C} {n = q} x y)
    ≡ _+ₖ_ {G = D} {n = q}
      (subst (λ G → EM G q) p x) (subst (λ G → EM G q) p y))
  (λ q x y → substRefl {B = λ G → EM G q} (_+ₖ_ {G = C} {n = q} x y)
    ∙ cong₂ (_+ₖ_ {G = C} {n = q})
      (sym (substRefl {B = λ G → EM G q} x))
      (sym (substRefl {B = λ G → EM G q} y)))

module Change (B : Type) (C D : B → AbGroup ℓ-zero)
  (paths : (b : B) → C b ≡ D b) where
  module S = Local.At B C
  module T = Local.At B D

  cochains : (q : ℕ) → typ (S.Cochains q) ≃ typ (T.Cochains q)
  cochains q = equivΠCod (λ b → pathToEquiv (cong (λ G → EM G q) (paths b)))

  cohomology : (q : ℕ) → AbGroupIso (S.group q) (T.group q)
  fst (cohomology q) = ST.setTruncIso (equivToIso (cochains q))
  snd (cohomology q) = makeIsGroupHom
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ f g →
      cong ST.∣_∣₂ (funExt λ b → transport-add (paths b) q (f b) (g b))))

-- For a constant family the local addition is the ordinary addition.
-- The comparison is literally identity on the set-truncated cocycles.
constant-cohomology : (B : Type) (C : AbGroup ℓ-zero) (q : ℕ)
  → AbGroupIso (Local.At.group B (λ _ → C) q) (E.coHomGr q C B)
fst (constant-cohomology B C q) = idIso
snd (constant-cohomology B C q) = makeIsGroupHom (λ _ _ → refl)

module Trivialize (B : Pointed₀) (connected : isConnected 3 (typ B))
  (C : typ B → AbGroup ℓ-zero) where
  module P = Family B connected C
  module ChangeFamily = Change (typ B) C (λ _ → C (pt B)) P.coefficient-path

  cohomology : (q : ℕ)
    → AbGroupIso (Local.At.group (typ B) C q) (E.coHomGr q (C (pt B)) (typ B))
  cohomology q = compGroupIso (ChangeFamily.cohomology q)
    (constant-cohomology (typ B) (C (pt B)) q)

  cochain-at-point : (q : ℕ) (f : typ (Local.At.Cochains (typ B) C q))
    → fst (ChangeFamily.cochains q) f (pt B) ≡ f (pt B)
  cochain-at-point q f = cong
    (λ p → subst (λ G → EM G q) p (f (pt B))) P.coefficient-path-point
    ∙ substRefl {B = λ G → EM G q} (f (pt B))

