{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLoopFlatten where

-- The implemented integral product's target coordinate is the actual
-- finite loop-flattening map.  The generic block length and the pi
-- index version are connected by a displayed height PathP.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopReassociationNormalization as Normalize
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionLongRelativeLES as Identity
open import Hopf.StableRecognitionFiniteDecoderStep using (height-suc)

height-two : (k m : ℕ)
  → Height.height k (suc (suc m)) ≡ suc (suc (Height.height k m))
height-two zero m = refl
height-two (suc k) m = height-two k (suc m)

private
  map-compose : {X Y Z : Type} (f : Y → Z) (g : X → Y) (x : ST.∥ X ∥₂)
    → ST.map f (ST.map g x) ≡ ST.map (λ x → f (g x)) x
  map-compose f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module At (Z : Pointed₀) where
  flatten : (k l : ℕ) → (Ω^ l) ((Ω^ k) Z) →∙ (Ω^ (Height.height k l)) Z
  flatten zero l = id∙ ((Ω^ l) Z)
  flatten (suc k) l = flatten k (suc l) ∘∙ Reassociate.map l ((Ω^ k) Z)

  outer-loop : (k l : ℕ)
    → PathP (λ i → (Ω^ (suc l)) ((Ω^ k) Z) →∙ (Ω^ (height-suc k l i)) Z)
      (flatten k (suc l)) (Ω→ (flatten k l))
  outer-loop zero l = sym (Identity.loop-identity ((Ω^ l) Z))
  outer-loop (suc k) l = subst
    (λ final → PathP
      (λ i → (Ω^ (suc l)) ((Ω^ (suc k)) Z) →∙ (Ω^ (height-suc (suc k) l i)) Z)
      (flatten (suc k) (suc l)) final)
    (sym (Ω→∘∙ (flatten k (suc l)) (Reassociate.map l ((Ω^ k) Z))))
    (λ i → outer-loop k (suc l) i ∘∙ Reassociate.map (suc l) ((Ω^ k) Z))

  loop-flatten : (k m : ℕ)
    → (Ω^ (suc (suc m))) ((Ω^ k) Z)
      →∙ (Ω^ (suc (suc (Height.height k m)))) Z
  loop-flatten zero m = id∙ ((Ω^ (suc (suc m))) Z)
  loop-flatten (suc k) m = loop-flatten k (suc m)
    ∘∙ Reassociate.map (suc (suc m)) ((Ω^ k) Z)

  flatten-path : (k m : ℕ)
    → PathP (λ i → (Ω^ (suc (suc m))) ((Ω^ k) Z)
      →∙ (Ω^ (height-two k m i)) Z)
      (flatten k (suc (suc m))) (loop-flatten k m)
  flatten-path zero m = refl
  flatten-path (suc k) m i = flatten-path k (suc m) i
    ∘∙ Reassociate.map (suc (suc m)) ((Ω^ k) Z)

  transported-flatten : (k m : ℕ)
    → subst (λ d → (Ω^ (suc (suc m))) ((Ω^ k) Z) →∙ (Ω^ d) Z)
        (height-two k m) (flatten k (suc (suc m)))
      ≡ loop-flatten k m
  transported-flatten k m = fromPathP (flatten-path k m)

  opaque
    coordinate : (k m : ℕ) (x : fst (πGr (suc m) ((Ω^ k) Z)))
      → Iso.fun (fst (Pairing.loop-coordinate Z k m)) x
        ≡ ST.map (fst (loop-flatten k m)) x
    coordinate zero m = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
    coordinate (suc k) m x =
        coordinate k (suc m)
          (Iso.fun (fst (GrIso-πΩ-π {A = (Ω^ k) Z} (suc m))) x)
      ∙ cong (ST.map (fst (loop-flatten k (suc m))))
          (sym (Normalize.group-coordinate (suc m) ((Ω^ k) Z) x))
      ∙ map-compose (fst (loop-flatten k (suc m)))
          (fst (Reassociate.map (suc (suc m)) ((Ω^ k) Z))) x
