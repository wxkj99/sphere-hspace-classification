{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelEMLowDegree where

-- Pure geometric low-degree input.  No recognition, generation,
-- monomial enumeration, or spectral sequence is imported.  Vanishing
-- holds for EVERY abelian coefficient group, as needed at the Serre E2
-- page rather than just with scalar coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Connected using
  (isConnected; isConnectedSubtr; isConnected→isConnectedFun; module elim)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.Groups.Connected as Connected

lower-connected : {A : Type} (n m : ℕ) → n ≤ m → isConnected m A → isConnected n A
lower-connected {A} n m bound connected = isConnectedSubtr n (fst bound)
  (subst (λ k → isConnected k A) (sym (snd bound)) connected)

K : ℕ → Type
K = EM ℤ/2

connected : (N : ℕ) → isConnected (suc N) (K N)
connected N = isConnectedEM N

module Zero (N : ℕ) (positive : 0 < N) (G : AbGroup ℓ-zero) where
  private
    c : isConnected 2 (K N)
    c = lower-connected 2 (suc N) (suc-≤-suc positive) (connected N)

  unit-iso : Iso (fst G) (E.coHom 0 G (K N))
  Iso.fun unit-iso = Connected.G→H⁰ c G
  Iso.inv unit-iso = Connected.H⁰→G c G
  Iso.sec unit-iso = Connected.H⁰→G→H⁰ c G
  Iso.ret unit-iso = Connected.G→H⁰→G c G

  unit-group-iso : AbGroupIso G (E.coHomGr 0 G (K N))
  fst unit-group-iso = unit-iso
  snd unit-group-iso = makeIsGroupHom (λ _ _ → refl)

  constant-formula : (g : fst G) → Iso.fun unit-iso g ≡ ST.∣ (λ _ → g) ∣₂
  constant-formula g = refl

module Positive (N q : ℕ) (positive : 0 < q) (below : q < N) (G : AbGroup ℓ-zero) where
  private
    level : ℕ
    level = suc (suc q)

    source-connected : isConnected level (K N)
    source-connected = lower-connected level (suc N) (suc-≤-suc below) (connected N)

    collapse : K N → Unit
    collapse _ = tt

    restriction : Iso (Unit → EM G q) (K N → EM G q)
    restriction = elim.isIsoPrecompose collapse level (λ _ → EM G q , hLevelEM G q)
      (isConnected→isConnectedFun level source-connected)

    unit-evaluation : Iso (Unit → EM G q) (EM G q)
    Iso.fun unit-evaluation f = f tt
    Iso.inv unit-evaluation x _ = x
    Iso.sec unit-evaluation _ = refl
    Iso.ret unit-evaluation f = funExt λ { tt → refl }

    target-connected : isConnected 2 (EM G q)
    target-connected = lower-connected 2 (suc q) (suc-≤-suc positive) (isConnectedEM q)

  cochain-iso : Iso (K N → EM G q) (EM G q)
  cochain-iso = compIso (invIso restriction) unit-evaluation

  contractible : isContr (E.coHom q G (K N))
  contractible = isOfHLevelRetractFromIso 0 (ST.setTruncIso cochain-iso)
    (isOfHLevelRetractFromIso 0 Tr.setTruncTrunc2Iso target-connected)

  zero : (x : E.coHom q G (K N)) → x ≡ E.0ₕ q
  zero x = isContr→isProp contractible x (E.0ₕ q)
