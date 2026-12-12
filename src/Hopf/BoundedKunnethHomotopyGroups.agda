{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethHomotopyGroups where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt; isOfHLevelUnit)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using
  (π; π'; πHom; hLevΩ+; GroupHomπ≅π'PathP-hom)
open import Cubical.Homotopy.Group.Properties using (connectedFun→πEquiv)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST

raise : ∀ {u v} {X : Type} → u ≤ v → isOfHLevel u X → isOfHLevel v X
raise {X = X} (d , p) h = subst (λ n → isOfHLevel n X) p (isOfHLevelPlus d h)

weaken : ∀ {u v} {X : Type} → u ≤ v → isConnected v X → isConnected u X
weaken {u} {X = X} (d , p) c =
  isConnectedSubtr u d (subst (λ n → isConnected n X) (sym p) c)

-- The sphere and iterated-loop descriptions induce the same map on
-- homotopy groups. Transport the equivalence, retaining the given map.
sphere-to-loop : {A B : Pointed₀} (k : ℕ) (f : A →∙ B)
  → isEquiv (ST.map {A = S₊∙ (suc k) →∙ A} (f ∘∙_))
  → isEquiv (πHom k f .fst)
sphere-to-loop k f e = transport
  (λ i → isEquiv (GroupHomπ≅π'PathP-hom k f (~ i) .fst)) e

-- Whitehead uses the image of the source basepoint. Pointed path
-- induction removes the chosen path to the original target basepoint.
image-basepoint : {A B : Pointed₀} (k : ℕ) (f : A →∙ B)
  → isEquiv (πHom k f .fst)
  → isEquiv (πHom {A = A} {B = (typ B , f .fst (pt A))}
      k (f .fst , refl) .fst)
image-basepoint {A} {B} k = →∙J
  (λ b f → isEquiv (πHom {A = A} {B = (typ B , b)} k f .fst)
    → isEquiv (πHom {A = A} {B = (typ B , f .fst (pt A))}
        k (f .fst , refl) .fst)) (λ f e → e)

below : (a k : ℕ) (X : Pointed₀) → isConnected (suc a) (typ X)
  → suc k < a → isContr (π (suc k) X)
below a k X connected bound = isOfHLevelRetractFromIso 0
  (equivToIso (connectedFun→πEquiv k constant
    (isConnected→isConnectedFun (3 + k)
      (weaken (suc-≤-suc bound) connected)) .fst))
  (ST.isContr→isContrSetTrunc
    (hLevΩ+ {A = (Unit , tt)} 0 (suc k) (isOfHLevelUnit (suc k + 0))))
  where
  constant : X →∙ (Unit , tt)
  constant = (λ _ → tt) , refl

-- At the first degree above the window, the iterated loop type is a
-- proposition. Its basepoint makes it contractible; this includes the
-- boundary degree where an extra contractibility level is unavailable.
above : (t k : ℕ) (X : Pointed₀)
  → isOfHLevel (suc (suc t)) (typ X)
  → t < suc k → isContr (π (suc k) X)
above t k X truncated bound = ST.isContr→isContrSetTrunc
  (pt ((Ω^ suc k) X) , λ x → prop (pt ((Ω^ suc k) X)) x)
  where
  prop : isProp (typ ((Ω^ suc k) X))
  prop = hLevΩ+ 1 (suc k)
    (subst (λ n → isOfHLevel n (typ X)) (sym (+-comm (suc k) 1))
      (raise (suc-≤-suc bound) truncated))
