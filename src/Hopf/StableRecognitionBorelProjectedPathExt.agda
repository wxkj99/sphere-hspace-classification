{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelProjectedPathExt where

-- Maps from an n-connected source into an n-truncated target are
-- naturally constant at the chosen point.  Consequently projected
-- homotopies are determined by their projected value at that point,
-- even when the projection target has NO truncation bound.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (homotopyNatural)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Homotopy.Connected using
  (isConnected; isConnected→isConnectedFun; module elim)

module At (A : Pointed₀) (B : Type) (n : ℕ)
  (connected : isConnected n (typ A)) (truncated : isOfHLevel n B) where
  private
    collapse : typ A → Unit
    collapse _ = tt

    restriction : Iso (Unit → B) (typ A → B)
    restriction = elim.isIsoPrecompose collapse n (λ _ → B , truncated)
      (isConnected→isConnectedFun n connected)

    constant : B → typ A → B
    constant b _ = b

  contraction : (f : typ A → B) → f ≡ constant (f (pt A))
  contraction f = sym (Iso.sec restriction f)
    ∙ cong constant (cong (λ g → g (pt A)) (Iso.sec restriction f))

  module Projection (Z : Type) (π : B → Z) where
    private
      natural : {f g : typ A → B} (h : f ≡ g) (a : typ A)
        → cong (λ v → π (v a)) h ∙ cong (λ v → π (v a)) (contraction g)
          ≡ cong (λ v → π (v a)) (contraction f) ∙ cong (λ v → π (v (pt A))) h
      natural {f} {g} h a =
        sym (cong-∙ (λ v → π (v a)) h (contraction g))
        ∙ cong (cong (λ v → π (v a))) (sym (homotopyNatural contraction h))
        ∙ cong-∙ (λ v → π (v a)) (contraction f) _

    from-point : {f g : typ A → B} (h h' : f ≡ g)
      → cong (λ v → π (v (pt A))) h ≡ cong (λ v → π (v (pt A))) h'
      → (a : typ A) → cong (λ v → π (v a)) h ≡ cong (λ v → π (v a)) h'
    from-point {f} {g} h h' at-point a = isoFunInjective
      (equivToIso (compPathrEquiv (cong (λ v → π (v a)) (contraction g)))) _ _
      (natural h a
        ∙ cong (cong (λ v → π (v a)) (contraction f) ∙_) at-point
        ∙ sym (natural h' a))
