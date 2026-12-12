{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethExternal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SmashProduct.Base using (SmashPt; proj; ⋀→Smash; SmashAdjIso)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; cupH; pullH)
open import LW.CohCartan using (substH-β)
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
import Hopf.BoundedKunnethCoordinates as C

sumH : ∀ {X : Type} n count → (Fin count → H n X) → H n X
sumH n zero f = E.0ₕ n {G = ℤ/2}
sumH n (suc count) f = E._+ₕ_ {n = n} {G = ℤ/2} (f fz) (sumH n count (λ i → f (fs i)))

class-sum : ∀ {X : Type} n count (f : Fin count → X → EM ℤ/2 n)
  → ST.∣ (λ x → C.sum n count (λ i → f i x)) ∣₂
  ≡ sumH n count (λ i → ST.∣ f i ∣₂)
class-sum n zero f = refl
class-sum n (suc count) f = cong (E._+ₕ_ {n = n} {G = ℤ/2} ST.∣ f fz ∣₂)
  (class-sum n count (λ i → f (fs i)))

pointed-representative : (X : Pointed₀) (n : ℕ) → 1 ≤ n → (x : H n (typ X))
  → PT.∥ (Σ[ f ∈ (X →∙ K n) ] (ST.∣ f .fst ∣₂ ≡ x)) ∥₁
pointed-representative X zero positive x = Empty.rec (¬-<-zero positive)
pointed-representative X (suc n) positive = E.coHomPointedElim n (pt X)
  (λ _ → PT.squash₁) λ f p → PT.∣ ((f , p) , refl) ∣₁

opaque
  curry-smash : ∀ (A B : Pointed₀) N → SmashPt A B →∙ K N → A →∙ MapK B N
  curry-smash A B N f = Iso.fun SmashAdjIso (f ∘∙ (⋀→Smash , refl))
  curry-smash-β : ∀ (A B : Pointed₀) N (f : SmashPt A B →∙ K N) x y
    → curry-smash A B N f .fst x .fst y ≡ f .fst (proj x y)
  curry-smash-β A B N f x y = refl

-- Descent from the concrete EM-valued sum to ordinary cohomology. The
-- degree casts are those of the specified cup model, not fresh choices.
module Model (B : Pointed₀) (N a count : ℕ)
  (left right : Fin count → ℕ)
  (grade : ∀ i → left i +' right i ≡ N)
  (lower : ∀ i → a ≤ left i)
  (β : (i : Fin count) → B →∙ K (right i)) where
  module M = C.Model B N a count left right grade lower β
  module Decompose (equivalent : M.Comparison) (A : Pointed₀)
    (connectedA : isConnected (suc a) (typ A)) where
    module D = M.Decompose equivalent A connectedA

    coefficient : (A →∙ MapK B N) → (i : Fin count) → H (left i) (typ A)
    coefficient f i = ST.∣ D.coefficients f i .fst ∣₂

    opaque
      class-formula : (f : A →∙ MapK B N)
        → ST.∣ (λ xy → f .fst (xy .fst) .fst (xy .snd)) ∣₂
        ≡ sumH N count (λ i → subst (λ d → H d (typ A × typ B)) (grade i)
            (cupH (left i) (right i)
              (pullH (left i) fst (coefficient f i)) (pullH (right i) snd ST.∣ β i .fst ∣₂)))
      class-formula f = cong ST.∣_∣₂ (funExt λ xy → D.external-formula f (xy .fst) (xy .snd))
        ∙ class-sum N count (λ i xy → subst (EM ℤ/2) (grade i)
            (Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = left i} {m = right i}
              (D.coefficients f i .fst (xy .fst)) (β i .fst (xy .snd))))
        ∙ cong (sumH N count) (funExt λ i → sym (substH-β (left i +' right i) N (grade i)
            (λ xy → Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = left i} {m = right i}
              (D.coefficients f i .fst (xy .fst)) (β i .fst (xy .snd)))))
