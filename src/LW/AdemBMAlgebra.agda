{-# OPTIONS --safe #-}
module LW.AdemBMAlgebra where

open import Cubical.Foundations.Prelude

opaque
  -- Pure path algebra: no cohomology, transport, or Steenrod implementation
  -- is visible while this distributivity/associativity composite is checked.
  expand-quadratic : ∀ {ℓ} (P Q R S U : Type ℓ)
    (addQ : Q → Q → Q) (addU : U → U → U)
    (cup : P → P → Q) (up : P → R → S) (up' : P → S → U)
    (mult : Q → R → U)
    (dist : (a b : Q) (h : R) → mult (addQ a b) h ≡ addU (mult a h) (mult b h))
    (assoc : (u v : P) (h : R) → mult (cup u v) h ≡ up' u (up v h))
    (u v : P) (t : Q) (h : R) → t ≡ addQ (cup u v) (cup v v)
    → mult t h ≡ addU (up' u (up v h)) (up' v (up v h))
  expand-quadratic P Q R S U addQ addU cup up up' mult dist assoc u v t h p =
    cong (λ (z : Q) → mult z h) p
    ∙ dist (cup u v) (cup v v) h
    ∙ cong₂ addU (assoc u v h) (assoc v v h)
