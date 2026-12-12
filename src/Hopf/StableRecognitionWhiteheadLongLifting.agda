{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLongLifting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivCong; congEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (≤-sucℕ; ≤SumRight; suc-≤-suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethHomotopyGroups as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadTransitionLifting as Adjacent

module At (D Z : Pointed₀) where
  module W = Tower.At Z

  -- A literal finite composite of the original transition maps.
  down : (a t : ℕ) → W.space∙ (t + a) →∙ W.space∙ a
  down a zero = idfun∙ (W.space∙ a)
  down a (suc t) = down a t ∘∙ W.transition∙ (t + a)

  trunc-down : (a t : ℕ) → Tr.∥ typ Z ∥ (suc (t + a)) → Tr.∥ typ Z ∥ (suc a)
  trunc-down a t = Tr.rec
    (Connectivity.raise (suc-≤-suc ≤SumRight) (Tr.isOfHLevelTrunc (suc a)))
    Tr.∣_∣ₕ

  trunc-zero : (a : ℕ) (z : Tr.∥ typ Z ∥ (suc a)) → trunc-down a zero z ≡ z
  trunc-zero a = Tr.elim
    (λ _ → isOfHLevelPath (suc a) (Tr.isOfHLevelTrunc (suc a)) _ _)
    (λ _ → refl)

  trunc-step : (a t : ℕ) (z : Tr.∥ typ Z ∥ (suc (suc (t + a))))
    → trunc-down a (suc t) z ≡ trunc-down a t (W.lower-trunc (t + a) z)
  trunc-step a t = Tr.elim
    (λ _ → isOfHLevelPath (suc (suc (t + a)))
      (Connectivity.raise (suc-≤-suc (≤-sucℕ {n = t + a}))
        (Connectivity.raise (suc-≤-suc ≤SumRight) (Tr.isOfHLevelTrunc (suc a)))) _ _)
    (λ _ → refl)

  -- The same finite composite with a computationally preserved point.
  -- This form may be used by the strict smash recursor.  The equality
  -- below retains its relationship to the original pointed composite.
  strict-down : (a t : ℕ) → W.space∙ (t + a) →∙ W.space∙ a
  fst (strict-down a t) (z , p) = z , cong (trunc-down a t) p
  snd (strict-down a t) = refl

  strict-normalization : (a t : ℕ) → strict-down a t ≡ down a t
  strict-normalization a zero = ΣPathP
    (funExt (λ { (z , p) i → z , (λ j → trunc-zero a (p j) i) }) , refl)
  strict-normalization a (suc t) = ΣPathP
    (funExt (λ { (z , p) i → z , (λ j → trunc-step a t (p j) i) }) , rUnit refl)
    ∙ cong (_∘∙ W.transition∙ (t + a)) (strict-normalization a t)

  iter-post : (a t : ℕ) → (D →∙ W.space∙ (t + a)) → D →∙ W.space∙ a
  iter-post a zero f = f
  iter-post a (suc t) f = iter-post a t (W.transition∙ (t + a) ∘∙ f)

  iter-isEquiv : (a t : ℕ)
    → isConnected (suc (t + a)) (typ D) → isEquiv (iter-post a t)
  iter-isEquiv a zero connected = snd (idEquiv _)
  iter-isEquiv a (suc t) connected = snd (compEquiv
    (Adjacent.At.post-equivalence D Z (t + a) connected)
    (iter-post a t , iter-isEquiv a t (Connectivity.weaken ≤-sucℕ connected)))

  iter-normalization : (a t : ℕ) (f : D →∙ W.space∙ (t + a))
    → iter-post a t f ≡ down a t ∘∙ f
  iter-normalization a zero f = sym (∘∙-idʳ f)
  iter-normalization a (suc t) f = iter-normalization a t _
    ∙ sym (∘∙-assoc (down a t) (W.transition∙ (t + a)) f)

  post-equivalence : (a t : ℕ)
    → isConnected (suc (t + a)) (typ D)
    → (D →∙ W.space∙ (t + a)) ≃ (D →∙ W.space∙ a)
  fst (post-equivalence a t connected) f = down a t ∘∙ f
  snd (post-equivalence a t connected) = subst isEquiv
    (funExt (iter-normalization a t)) (iter-isEquiv a t connected)

  strict-post-equivalence : (a t : ℕ)
    → isConnected (suc (t + a)) (typ D)
    → (D →∙ W.space∙ (t + a)) ≃ (D →∙ W.space∙ a)
  fst (strict-post-equivalence a t connected) f = strict-down a t ∘∙ f
  snd (strict-post-equivalence a t connected) = subst isEquiv
    (cong (λ g f → g ∘∙ f) (sym (strict-normalization a t)))
    (snd (post-equivalence a t connected))

  -- Specified finite-length faces are lifted with their exact beta
  -- data, at every dimension needed by the relative pairing cubes.
  module LiftingData (a t : ℕ) (connected : isConnected (suc (t + a)) (typ D)) where
    equivalence = post-equivalence a t connected

    path : (f g : D →∙ W.space∙ (t + a))
      (p : down a t ∘∙ f ≡ down a t ∘∙ g)
      → isContr (fiber (cong {x = f} {y = g} (fst equivalence)) p)
    path f g = equiv-proof (isEquivCong equivalence)

    square : {f g : D →∙ W.space∙ (t + a)} (p q : f ≡ g)
      (h : cong (fst equivalence) p ≡ cong (fst equivalence) q)
      → isContr (fiber (cong {x = p} {y = q} (cong (fst equivalence))) h)
    square p q = equiv-proof (isEquivCong (congEquiv equivalence))

    cube : {f g : D →∙ W.space∙ (t + a)} {p q : f ≡ g}
      (h k : p ≡ q)
      (c : cong (cong (fst equivalence)) h ≡ cong (cong (fst equivalence)) k)
      → isContr (fiber (cong {x = h} {y = k} (cong (cong (fst equivalence)))) c)
    cube h k = equiv-proof (isEquivCong (congEquiv (congEquiv equivalence)))
