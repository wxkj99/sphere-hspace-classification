{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLifting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong; congEquiv)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ-contractSnd)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import Hopf.StableRecognitionWhiteheadTower as Tower

-- Pointed maps out of a truncation are controlled by the same truncation
-- level as unpointed maps.  The recursor's point computation is retained.
pointed-truncIso : (D T : Pointed₀) (c : ℕ)
  → isOfHLevel (suc c) (typ T)
  → Iso ((Tr.∥ typ D ∥ (suc c) , Tr.∣ pt D ∣ₕ) →∙ T) (D →∙ T)
Iso.fun (pointed-truncIso D T c hT) (f , p) = (λ x → f Tr.∣ x ∣ₕ) , p
Iso.inv (pointed-truncIso D T c hT) (f , p) = Tr.rec hT f , p
Iso.sec (pointed-truncIso D T c hT) (f , p) = refl
Iso.ret (pointed-truncIso D T c hT) (f , p) i = (λ x → eta x i) , p
  where
  eta : (x : Tr.∥ typ D ∥ (suc c))
    → Tr.rec hT (λ y → f Tr.∣ y ∣ₕ) x ≡ f x
  eta = Tr.elim (λ x → isOfHLevelPath (suc c) hT _ _) (λ _ → refl)

-- Evaluation at the specified point is an equivalence for a
-- contractible domain; its literal fiber is the pointed mapping type.
contractible-domain-maps : (D T : Pointed₀)
  → isContr (typ D) → isContr (D →∙ T)
contractible-domain-maps D T hD =
  equiv-proof (isoToIsEquiv evaluation) (pt T)
  where
  evaluation : Iso (typ D → typ T) (typ T)
  Iso.fun evaluation f = f (pt D)
  Iso.inv evaluation t _ = t
  Iso.sec evaluation t = refl
  Iso.ret evaluation f i x = f (isContr→isProp hD (pt D) x i)

connected-truncated-maps : (D T : Pointed₀) (c : ℕ)
  → isConnected (suc c) (typ D)
  → isOfHLevel (suc c) (typ T)
  → isContr (D →∙ T)
connected-truncated-maps D T c hD hT = isOfHLevelRetractFromIso 0
  (invIso (pointed-truncIso D T c hT))
  (contractible-domain-maps
    (Tr.∥ typ D ∥ (suc c) , Tr.∣ pt D ∣ₕ) T hD)

module Lifting (D Z : Pointed₀) (c : ℕ)
  (connected : isConnected (suc c) (typ D)) where
  module W = Tower.At Z

  Truncated : Pointed₀
  Truncated = Tr.∥ typ Z ∥ (suc c) , Tr.∣ pt Z ∣ₕ

  Maps : Type
  Maps = D →∙ Z

  LiftedMaps : Type
  LiftedMaps = D →∙ W.space∙ c

  TruncatedMaps : Type
  TruncatedMaps = D →∙ Truncated

  constant : TruncatedMaps
  constant = (λ _ → Tr.∣ pt Z ∣ₕ) , refl

  truncate : Maps → TruncatedMaps
  truncate (f , p) = (λ x → Tr.∣ f x ∣ₕ) , cong Tr.∣_∣ₕ p

  forget : LiftedMaps → Maps
  forget (g , p) = (λ x → fst (g x)) , cong fst p

  -- A pointed map into the actual cover is exactly a pointed map into
  -- Z together with a specified pointed null homotopy after truncation.
  -- Both inverse laws below are computation, including the basepoint face.
  nullhomotopyIso : Iso LiftedMaps (fiber truncate constant)
  Iso.fun nullhomotopyIso (g , p) = forget (g , p) ,
    (λ i → (λ x → snd (g x) i) , (λ j → snd (p j) i))
  Iso.inv nullhomotopyIso ((f , p) , h) =
    (λ x → f x , (λ i → fst (h i) x)) ,
    (λ j → p j , (λ i → snd (h i) j))
  Iso.sec nullhomotopyIso z = refl
  Iso.ret nullhomotopyIso z = refl

  truncated-maps-contractible : isContr TruncatedMaps
  truncated-maps-contractible = connected-truncated-maps D Truncated c
    connected (Tr.isOfHLevelTrunc (suc c))

  forget-equivalence : LiftedMaps ≃ Maps
  forget-equivalence = compEquiv (isoToEquiv nullhomotopyIso)
    (Σ-contractSnd (λ f → isContr→isContrPath
      truncated-maps-contractible (truncate f) constant))

  forget-isEquiv : isEquiv forget
  forget-isEquiv = snd forget-equivalence

  -- This includes the equality to the specified underlying map.  Merely
  -- showing the type of all cover-valued maps is connected would not do.
  unique-lift : (f : Maps) → isContr (fiber forget f)
  unique-lift = equiv-proof forget-isEquiv

  -- Higher boundary data are supplied explicitly.  These are fibers of
  -- the corresponding path maps, so the chosen endpoints/faces and their
  -- projection equalities are part of the claim, not erased conditions.
  unique-path-lift : (g h : LiftedMaps) (p : forget g ≡ forget h)
    → isContr (fiber (cong {x = g} {y = h} forget) p)
  unique-path-lift g h = equiv-proof (isEquivCong forget-equivalence)

  unique-square-lift : {g h : LiftedMaps} (p q : g ≡ h)
    (s : cong forget p ≡ cong forget q)
    → isContr (fiber (cong {x = p} {y = q} (cong forget)) s)
  unique-square-lift p q = equiv-proof
    (isEquivCong (congEquiv forget-equivalence))

  unique-cube-lift : {g h : LiftedMaps} {p q : g ≡ h}
    (s t : p ≡ q) (u : cong (cong forget) s ≡ cong (cong forget) t)
    → isContr (fiber (cong {x = s} {y = t} (cong (cong forget))) u)
  unique-cube-lift s t = equiv-proof
    (isEquivCong (congEquiv (congEquiv forget-equivalence)))
