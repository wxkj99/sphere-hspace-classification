{-# OPTIONS --safe #-}
module Hopf.FiberExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; equiv-proof)
open import Cubical.Foundations.Isomorphism using (isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedFun; module elim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as H
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (isContr-Hⁿ⁺¹[Unit,G])

private
  Hᵗ : ℕ → Type → Type
  Hᵗ t = H.coHom t ℤ/2
  pull : {X Y : Type} (t : ℕ) → (X → Y) → Hᵗ t Y → Hᵗ t X
  pull t = H.coHomFun {G = ℤ/2} t
  z : (t : ℕ) {X : Type} → Hᵗ t X
  z t = H.0ₕ t {G = ℤ/2}

-- MV for * ← D → F: (0,η) glues precisely when the restrictions agree.
cofiber-lift : (t : ℕ) {D F : Type} (ell : D → F) (η : Hᵗ t F)
             → pull t ell η ≡ z t
             → PT.∥ Σ[ ξ ∈ Hᵗ t (cofib ell) ] (pull t inr ξ ≡ η) ∥₁
cofiber-lift t {D} {F} ell η p = PT.map witness
  (M.Ker-Δ⊂Im-i t (z t , η) (cong (H._-ₕ_ {n = t} {G = ℤ/2} (z t)) p
                             ∙ H.rCancelₕ t {G = ℤ/2} (z t)))
  where
  module M = MV ℤ/2 Unit F D (λ _ → tt) ell
  β : (ξ : Hᵗ t (cofib ell)) → pull t inr ξ ≡ M.i t .fst ξ .snd
  β = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
  witness : Σ[ ξ ∈ Hᵗ t (cofib ell) ] (M.i t .fst ξ ≡ (z t , η))
          → Σ[ ξ ∈ Hᵗ t (cofib ell) ] (pull t inr ξ ≡ η)
  witness (ξ , eq) = ξ , β ξ ∙ cong snd eq

comparison-isomorphism : (t : ℕ) {C X : Type} (c : C → X)
                       → isConnectedFun (2 + t) c → isEquiv (pull t c)
comparison-isomorphism t c conn = isoToIsEquiv (ST.setTruncIso
  (elim.isIsoPrecompose c (2 + t) (λ _ → EM ℤ/2 t , hLevelEM ℤ/2 t) conn))

kernel→image-equiv : (t : ℕ) {D F X : Type} (ell : D → F) (c : cofib ell → X)
                   → isEquiv (pull t c) → (η : Hᵗ t F) → pull t ell η ≡ z t
                   → PT.∥ Σ[ θ ∈ Hᵗ t X ] (pull t (λ x → c (inr x)) θ ≡ η) ∥₁
kernel→image-equiv t {D} {F} {X} ell c e η p = PT.map descend (cofiber-lift t ell η p)
  where
  pull-comp : (θ : Hᵗ t X) → pull t (λ x → c (inr x)) θ ≡ pull t inr (pull t c θ)
  pull-comp = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
  descend : Σ[ ξ ∈ Hᵗ t (cofib ell) ] (pull t inr ξ ≡ η)
          → Σ[ θ ∈ Hᵗ t X ] (pull t (λ x → c (inr x)) θ ≡ η)
  descend (ξ , q) with equiv-proof e ξ .fst
  ... | θ , r = θ , pull-comp θ ∙ cong (pull t inr) r ∙ q

-- For the canonical fiber comparison c, c (inr x) computes to p x.
kernel→image : (t : ℕ) {D F X : Type} (ell : D → F) (c : cofib ell → X)
             → isConnectedFun (2 + t) c → (η : Hᵗ t F) → pull t ell η ≡ z t
             → PT.∥ Σ[ θ ∈ Hᵗ t X ] (pull t (λ x → c (inr x)) θ ≡ η) ∥₁
kernel→image t ell c conn = kernel→image-equiv t ell c (comparison-isomorphism t c conn)

-- The other inclusion uses only the cone, not connectivity. The positive
-- degree is necessary here: these are unreduced cohomology groups.
image→kernel : (n : ℕ) {D F X : Type} (ell : D → F) (c : cofib ell → X)
             → (θ : Hᵗ (suc n) X)
             → pull (suc n) ell (pull (suc n) (λ x → c (inr x)) θ) ≡ z (suc n)
image→kernel n {D} ell c = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
  cong ST.∣_∣₂ (funExt λ d i → f (c (push d (~ i))))
  ∙ cong (pull (suc n) (λ (_ : D) → tt))
      (isContr→isProp (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n)
         ST.∣ (λ _ → f (c (inl tt))) ∣₂ (z (suc n)))
