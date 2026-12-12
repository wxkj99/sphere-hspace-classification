{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadHighMapping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-assoc; +-comm)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; SmashAdjIso)
open import Cubical.Homotopy.Connected using (isConnected)
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadRowChoices as Bounds
import Hopf.StableRecognitionSmashConnectivity as Smash

-- These are the actual high-end mapping types occurring after one
-- variable of the relative square has been put into a fiber.  Their
-- full types, including pointed homotopies, are contractible uniformly
-- in all parameters; no family of merely inhabited fillers is chosen.
module Right (Y₁ Y₂ Y₃ : Pointed₀) (a v u : ℕ) where
  b t c : ℕ
  b = suc v
  t = suc u
  c = a + b
  private
    module W = Tower.At Y₁
    module R = Bounds.LayerBounds Y₂ b t
    module T = Bounds.LayerBounds Y₃ c t

  High Layer Target Domain : Pointed₀
  High = W.space∙ (t + a)
  Layer = R.L.Layer
  Target = T.L.Layer
  Domain = High ⋀∙ Layer

  degree : suc ((t + a) + v) ≡ t + c
  degree = sym (+-suc (t + a) v) ∙ sym (+-assoc t a b)

  connected : isConnected (t + c) (typ Domain)
  connected = subst (λ n → isConnected n (typ Domain)) degree
    (Smash.smash-connected (t + a) v High Layer (W.connected (t + a)) R.connected)

  contractible : isContr (Domain →∙ Target)
  contractible = Smash.smash-maps-contractible (t + a) v High Layer Target
    (W.connected (t + a)) R.connected
    (subst (λ n → isOfHLevel n (typ Target)) (sym degree) T.truncated)

  curried-contractible : isContr (High →∙ (Layer →∙ Target ∙))
  curried-contractible = isOfHLevelRetractFromIso 0 (invIso SmashAdjIso) contractible

  constant : Domain →∙ Target
  constant = (λ _ → pt Target) , refl

  curried-constant : High →∙ (Layer →∙ Target ∙)
  curried-constant = (λ _ → (λ _ → pt Target) , refl) , refl

  null : (h : Domain →∙ Target) → h ≡ constant
  null h = isContr→isProp contractible h constant

  curried-null : (h : High →∙ (Layer →∙ Target ∙)) → h ≡ curried-constant
  curried-null h = isContr→isProp curried-contractible h curried-constant

  null-unique : (h : Domain →∙ Target) → isContr (h ≡ constant)
  null-unique h = isContr→isContrPath contractible h constant

  curried-null-unique : (h : High →∙ (Layer →∙ Target ∙))
    → isContr (h ≡ curried-constant)
  curried-null-unique h = isContr→isContrPath curried-contractible h curried-constant

module Left (Y₁ Y₂ Y₃ : Pointed₀) (w b u : ℕ) where
  a t c : ℕ
  a = suc w
  t = suc u
  c = a + b
  private
    module L = Bounds.LayerBounds Y₁ a t
    module W = Tower.At Y₂
    module T = Bounds.LayerBounds Y₃ c t

  Layer High Target Domain : Pointed₀
  Layer = L.L.Layer
  High = W.space∙ (t + b)
  Target = T.L.Layer
  Domain = Layer ⋀∙ High

  degree : suc (w + (t + b)) ≡ t + c
  degree = cong suc (+-comm w (t + b))
    ∙ sym (+-suc (t + b) w)
    ∙ sym (+-assoc t b a)
    ∙ cong (t +_) (+-comm b a)

  connected : isConnected (t + c) (typ Domain)
  connected = subst (λ n → isConnected n (typ Domain)) degree
    (Smash.smash-connected w (t + b) Layer High L.connected (W.connected (t + b)))

  contractible : isContr (Domain →∙ Target)
  contractible = Smash.smash-maps-contractible w (t + b) Layer High Target
    L.connected (W.connected (t + b))
    (subst (λ n → isOfHLevel n (typ Target)) (sym degree) T.truncated)

  constant : Domain →∙ Target
  constant = (λ _ → pt Target) , refl

  null : (h : Domain →∙ Target) → h ≡ constant
  null h = isContr→isProp contractible h constant

  null-unique : (h : Domain →∙ Target) → isContr (h ≡ constant)
  null-unique h = isContr→isContrPath contractible h constant
