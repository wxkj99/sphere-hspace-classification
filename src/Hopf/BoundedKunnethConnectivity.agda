{-# OPTIONS --safe #-}
module Hopf.BoundedKunnethConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr

-- A pointed mapping space is a retract of the fiber of restriction to
-- the basepoint. Connectivity of the source subtracts from the target
-- truncation level. This supplies the finite Whitehead bound used in
-- the internal Künneth argument.
opaque
  pointed-maps-truncated : (k b : ℕ) (B Y : Pointed₀)
    → isConnected (suc b) (typ B) → isOfHLevel (k + b) (typ Y)
    → isOfHLevel k (B →∙ Y)
  pointed-maps-truncated k b B Y conn truncated =
    isOfHLevelRetract k into out back
      (isOfHLevelPrecomposeConnected k b (λ _ → typ Y , truncated)
        point (isConnectedPoint b conn (pt B)) (λ _ → pt Y))
    where
    point : Unit → typ B
    point _ = pt B
    R : Type
    R = fiber (λ (f : typ B → typ Y) → λ (_ : Unit) → f (pt B))
      (λ _ → pt Y)
    into : (B →∙ Y) → R
    into (f , p) = f , funExt (λ _ → p)
    out : R → B →∙ Y
    out (f , p) = f , funExt⁻ p tt
    back : (f : B →∙ Y) → out (into f) ≡ f
    back _ = refl

-- The cover is the fiber of the actual truncation unit, so its
-- projection and its connectivity refer to the same specified map.
module Cover (n : ℕ) (Y : Pointed₀) where
  unit : typ Y → Tr.∥ typ Y ∥ n
  unit = Tr.∣_∣ₕ

  Space : Type
  Space = fiber unit (unit (pt Y))

  space : Pointed₀
  space = Space , pt Y , refl

  projection : space →∙ Y
  projection = fst , refl

  opaque
    unit-connected : isConnectedFun n unit
    unit-connected = elim.isConnectedPrecompose unit n
      (λ P → (λ f → Tr.elim (λ z → P z .snd) f) ,
        λ f → funExt (Tr.elimₕ n {hB = λ z → P z .snd} {g = f}))

    connected : isConnected n Space
    connected = unit-connected (unit (pt Y))
