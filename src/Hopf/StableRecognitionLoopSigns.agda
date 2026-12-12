{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLoopSigns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Path using (sym≡cong-sym)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionLongRelativeLES as Identity

signed : (odd : Bool) (X : Pointed₀) → Ω X →∙ Ω X
signed false X = idfun∙ (Ω X)
signed true X = Boundary.inverse-loop X

opaque
  loop-inverse : (X : Pointed₀)
    → Ω→ (Boundary.inverse-loop X) ≡ Boundary.inverse-loop (Ω X)
  loop-inverse X = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ p →
      (λ i j → doubleCompPath-filler refl (cong sym p) refl (~ i) j)
      ∙ sym (sym≡cong-sym p))

  loop-signed : (odd : Bool) (X : Pointed₀)
    → Ω→ (signed odd X) ≡ signed odd (Ω X)
  loop-signed false X = Identity.loop-identity (Ω X)
  loop-signed true X = loop-inverse X

  toggle : (odd : Bool) (X : Pointed₀)
    → signed odd X ∘∙ Boundary.inverse-loop X ≡ signed (not odd) X
  toggle false X = ∘∙-idʳ (Boundary.inverse-loop X)
  toggle true X = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

  step : {S T : Pointed₀} (odd : Bool) (g : S →∙ Ω T)
    → Ω→ (signed odd T ∘∙ g) ∘∙ Boundary.inverse-loop S
      ≡ signed (not odd) (Ω T) ∘∙ Ω→ g
  step {S} {T} odd g =
    cong (_∘∙ Boundary.inverse-loop S)
      (Ω→∘∙ (signed odd T) g
       ∙ cong (_∘∙ Ω→ g) (loop-signed odd T))
    ∙ ∘∙-assoc (signed odd (Ω T)) (Ω→ g) (Boundary.inverse-loop S)
    ∙ cong (signed odd (Ω T) ∘∙_) (sym (Boundary.inverse-natural g))
    ∙ sym (∘∙-assoc (signed odd (Ω T)) (Boundary.inverse-loop (Ω T)) (Ω→ g))
    ∙ cong (_∘∙ Ω→ g) (toggle odd (Ω T))
