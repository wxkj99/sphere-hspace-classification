{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadTransitionLifting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤-sucℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected)
import Hopf.BoundedKunnethHomotopyGroups as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLifting as Lifting

module At (D Z : Pointed₀) (c : ℕ)
  (connected : isConnected (suc (suc c)) (typ D)) where
  module W = Tower.At Z
  module S = Lifting.Lifting D Z (suc c) connected
  module T = Lifting.Lifting D Z c (Connectivity.weaken ≤-sucℕ connected)

  strict-post : S.LiftedMaps → T.LiftedMaps
  fst (strict-post f) z = W.transition c (fst f z)
  snd (strict-post f) i = W.transition c (snd f i)

  projects : (f : S.LiftedMaps) → T.forget (strict-post f) ≡ S.forget f
  projects f = refl

  strict-post-isEquiv : isEquiv strict-post
  strict-post-isEquiv = subst isEquiv
    (funExt λ f → retEq T.forget-equivalence (strict-post f))
    (snd (compEquiv S.forget-equivalence (invEquiv T.forget-equivalence)))

  post : S.LiftedMaps → T.LiftedMaps
  post f = W.transition∙ c ∘∙ f

  strict-to-pointed-composition : (f : S.LiftedMaps) → strict-post f ≡ post f
  strict-to-pointed-composition f = ΣPathP
    (refl , rUnit (cong (W.transition c) (snd f)))

  post-isEquiv : isEquiv post
  post-isEquiv = subst isEquiv (funExt strict-to-pointed-composition) strict-post-isEquiv

  post-equivalence : S.LiftedMaps ≃ T.LiftedMaps
  post-equivalence = post , post-isEquiv

  -- A specified bottom path is lifted with its exact beta equality.
  -- In particular this does not assert that an arbitrary incompatible
  -- boundary of a cube has a filler.
  path-lift : (f g : S.LiftedMaps) (p : post f ≡ post g)
    → isContr (fiber (cong {x = f} {y = g} post) p)
  path-lift f g = equiv-proof (isEquivCong post-equivalence)
