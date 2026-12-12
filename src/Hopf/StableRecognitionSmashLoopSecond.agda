{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (sym≡flipSquare)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; SmashAdjIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionPointedMappingNaturality as Natural
import Hopf.StableRecognitionPointedMappingLoopSecond as Second
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopSigns as Sign
import Hopf.StableRecognitionLESBoundaryNaturality as Inverse

odd : ℕ → Bool
odd zero = false
odd (suc k) = not (odd k)

move : (k : ℕ) (Z : Pointed₀) → (Ω^ k) (Ω Z) →∙ Ω ((Ω^ k) Z)
move zero Z = idfun∙ (Ω Z)
move (suc k) Z = Second.transpose ((Ω^ k) Z) ∘∙ Ω→ (move k Z)

opaque
  transpose-inverse : (Z : Pointed₀)
    → Second.transpose Z ≡ Inverse.inverse-loop (Ω Z)
  transpose-inverse Z = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ p → sym (sym≡flipSquare p))

  toggle-left : (b : Bool) (Z : Pointed₀)
    → Inverse.inverse-loop Z ∘∙ Sign.signed b Z ≡ Sign.signed (not b) Z
  toggle-left false Z = ∘∙-idˡ (Inverse.inverse-loop Z)
  toggle-left true Z = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

  move-sign : (k : ℕ) (Z : Pointed₀)
    → move k Z ≡ Sign.signed (odd k) ((Ω^ k) Z) ∘∙ Reassociate.map k Z
  move-sign zero Z = sym (∘∙-idˡ (idfun∙ (Ω Z)))
  move-sign (suc k) Z =
    cong₂ _∘∙_ (transpose-inverse ((Ω^ k) Z))
      (cong Ω→ (move-sign k Z)
       ∙ Ω→∘∙ (Sign.signed (odd k) ((Ω^ k) Z)) (Reassociate.map k Z)
       ∙ cong (_∘∙ Ω→ (Reassociate.map k Z)) (Sign.loop-signed (odd k) ((Ω^ k) Z)))
    ∙ sym (∘∙-assoc (Inverse.inverse-loop ((Ω^ (suc k)) Z))
      (Sign.signed (odd k) ((Ω^ (suc k)) Z)) (Ω→ (Reassociate.map k Z)))
    ∙ cong (_∘∙ Reassociate.map (suc k) Z) (toggle-left (odd k) ((Ω^ (suc k)) Z))

private
  opaque
    post-compose-action : (A Y W V Z : Pointed₀)
      (g : V →∙ Ω Z) (h : W →∙ V) (f : A →∙ (Y →∙ W ∙))
      → post∘∙ Y (g ∘∙ h) ∘∙ f
        ≡ post∘∙ Y g ∘∙ (post∘∙ Y h ∘∙ f)
    post-compose-action A Y W V Z g h f =
      →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
        (funExt λ a → ∘∙-assoc g h (fst f a))

    post-step : (A Y W V : Pointed₀) (h : W →∙ V) (f : A →∙ (Y →∙ W ∙))
      → post∘∙ Y (Ω→ h) ∘∙ (Mapping.At.step Y W ∘∙ Ω→ f)
        ≡ Mapping.At.step Y V ∘∙ Ω→ (post∘∙ Y h ∘∙ f)
    post-step A Y W V h f =
      sym (∘∙-assoc (post∘∙ Y (Ω→ h)) (Mapping.At.step Y W) (Ω→ f))
      ∙ cong (_∘∙ Ω→ f) (sym (Natural.Post.step Y W V h))
      ∙ ∘∙-assoc (Mapping.At.step Y V) (Ω→ (post∘∙ Y h)) (Ω→ f)
      ∙ cong (Mapping.At.step Y V ∘∙_) (sym (Ω→∘∙ (post∘∙ Y h) f))

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) where
  private
    module P = Mapping.Smash X Y Z μ

  loop-second : X ⋀∙ Ω Y →∙ Ω Z
  loop-second = Iso.inv SmashAdjIso (Second.loop-map Y Z ∘∙ P.curried)

  private
    module L = Mapping.Smash X (Ω Y) (Ω Z) loop-second

  curried : L.curried ≡ Second.loop-map Y Z ∘∙ P.curried
  curried = Iso.sec SmashAdjIso (Second.loop-map Y Z ∘∙ P.curried)

  opaque
    adjoint : (k : ℕ)
      → post∘∙ (Ω Y) (move k Z) ∘∙ L.adjoint k
        ≡ Second.loop-map Y ((Ω^ k) Z) ∘∙ P.adjoint k
    adjoint zero = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
      (funExt λ p → ∘∙-idʳ (fst L.curried p)
        ∙ cong (λ h → fst h p) curried)
    adjoint (suc k) =
      cong (post∘∙ (Ω Y) (move (suc k) Z) ∘∙_)
        (First.adjoint-step X (Ω Y) (Ω Z) loop-second k)
      ∙ post-compose-action ((Ω^ (suc k)) X) (Ω Y) ((Ω^ (suc k)) (Ω Z))
          (Ω (Ω ((Ω^ k) Z))) (Ω ((Ω^ k) Z))
          (Second.transpose ((Ω^ k) Z)) (Ω→ (move k Z))
          (Mapping.At.step (Ω Y) ((Ω^ k) (Ω Z)) ∘∙ Ω→ (L.adjoint k))
      ∙ cong (post∘∙ (Ω Y) (Second.transpose ((Ω^ k) Z)) ∘∙_)
          (post-step ((Ω^ k) X) (Ω Y) ((Ω^ k) (Ω Z)) (Ω ((Ω^ k) Z))
            (move k Z) (L.adjoint k)
           ∙ cong (λ h → Mapping.At.step (Ω Y) (Ω ((Ω^ k) Z)) ∘∙ Ω→ h) (adjoint k)
           ∙ cong (Mapping.At.step (Ω Y) (Ω ((Ω^ k) Z)) ∘∙_)
               (Ω→∘∙ (Second.loop-map Y ((Ω^ k) Z)) (P.adjoint k))
           ∙ sym (∘∙-assoc (Mapping.At.step (Ω Y) (Ω ((Ω^ k) Z)))
             (Ω→ (Second.loop-map Y ((Ω^ k) Z))) (Ω→ (P.adjoint k))))
      ∙ sym (∘∙-assoc (post∘∙ (Ω Y) (Second.transpose ((Ω^ k) Z)))
          (Mapping.At.step (Ω Y) (Ω ((Ω^ k) Z)) ∘∙ Ω→ (Second.loop-map Y ((Ω^ k) Z)))
          (Ω→ (P.adjoint k)))
      ∙ cong (_∘∙ Ω→ (P.adjoint k)) (Second.At.step Y ((Ω^ k) Z))
      ∙ ∘∙-assoc (Second.loop-map Y ((Ω^ (suc k)) Z))
          (Mapping.At.step Y ((Ω^ k) Z)) (Ω→ (P.adjoint k))
      ∙ cong (Second.loop-map Y ((Ω^ (suc k)) Z) ∘∙_)
          (sym (First.adjoint-step X Y Z μ k))
