{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalIntegralSplittingFiberTools where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (assoc; lUnit)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Hopf.FiberNullSplitting using (module Split)
import Hopf.CriticalLoopBoundary as Boundary

opaque
  merely-pointed : {A B : Pointed₀} → isConnected 3 (typ B)
    → (f g : A →∙ B) → fst f ≡ fst g → PT.∥ f ≡ g ∥₁
  merely-pointed {A} {B} connected f g path = PT.map (λ p → ΣPathP (path , p))
    (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPathP 1
      {A = λ i → path i (pt A) ≡ pt B}
      (isConnectedPath 2 connected (fst g (pt A)) (pt B)) (snd f) (snd g))))

  translate-class : (B : Pointed₀) → isConnected 3 (typ B)
    → ∀ {W R : Type} (decode : typ (Ω B) → R) (c : typ (Ω B)) (h : W → typ (Ω B))
    → Path ST.∥ (W → R) ∥₂ ST.∣ (λ w → decode (c ∙ h w)) ∣₂ ST.∣ (λ w → decode (h w)) ∣₂
  translate-class B connected {W} {R} decode c h = PT.rec (ST.squash₂ {A = W → R} _ _)
    (λ p → cong ST.∣_∣₂ (funExt λ w → cong decode (cong (_∙ h w) p ∙ sym (lUnit (h w)))))
    (Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPath 1
      (isConnectedPath 2 connected (pt B) (pt B)) c refl)))

-- The nullhomotopy only contributes a fixed loop at the fiber base.
-- That translation disappears in positive cohomology. The transposition
-- from the actual Ω-fiber equivalence is retained explicitly.
module LoopFiber (A B : Pointed₀) (f : A →∙ B)
  (null : (p : typ (Ω A)) → fst (Ω→ f) p ≡ refl)
  (connected : isConnected 4 (typ B)) where
  private
    module Q = Iso (ΩFibreIso f)
    module T = Split (typ (Ω A)) (typ (Ω B)) refl (fst (Ω→ f)) null
  coordinate : typ (Ω (Boundary.Fib f)) → typ (Ω (Ω B))
  coordinate g = snd (Iso.fun T.split (Q.fun g))
  inclusion : Ω B →∙ Boundary.Fib f
  inclusion = Boundary.include f , fst (Boundary.boundary f)
  prefix : typ (Ω (Ω B))
  prefix = sym (null refl) ∙ snd (Ω→ f)

  opaque
    coordinate-inverse : (γ : typ (Ω (Ω B)))
      → coordinate (Q.inv (refl , snd (Ω→ f) ∙ γ)) ≡ prefix ∙ γ
    coordinate-inverse γ = cong (λ z → snd (Iso.fun T.split z))
        (Q.sec (refl , snd (Ω→ f) ∙ γ))
      ∙ assoc (sym (null refl)) (snd (Ω→ f)) γ

    coordinate-include : (γ : typ (Ω (Ω B)))
      → coordinate (fst (Ω→ inclusion) γ) ≡ prefix ∙ flipSquare γ
    coordinate-include γ = cong coordinate (sym (snd (Boundary.boundary f) (flipSquare γ)))
      ∙ coordinate-inverse (flipSquare γ)

    coordinate-class : ∀ {W R : Type} (decode : typ (Ω (Ω B)) → R) (h : W → typ (Ω (Ω B)))
      → Path ST.∥ (W → R) ∥₂ ST.∣ (λ w → decode (coordinate (fst (Ω→ inclusion) (h w)))) ∣₂
        ST.∣ (λ w → decode (flipSquare (h w))) ∣₂
    coordinate-class decode h = cong ST.∣_∣₂ (funExt λ w → cong decode (coordinate-include (h w)))
      ∙ translate-class (Ω B) (isConnectedPath 3 connected (pt B) (pt B))
          decode prefix (λ w → flipSquare (h w))
