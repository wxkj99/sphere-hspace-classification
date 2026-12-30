{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Tensor where

open import Hopf.Projective.Base
open import LW.Stability using (poles)
open import Hopf.PrimaryFiber using (u)
open import Hopf.Squares using (component-natural)
open import Hopf.Projective.LoopProduct
open import Hopf.Projective.Series using (z)
open import Hopf.Projective.Powers using (x; generator; square)
open import Hopf.Projective.Construction

X = RP × Y

private
  open Gr X
  opaque
    series-σ : ∀ j → pull (suc (pow2 j)) (λ a → ev (at a)) (z j) ≡ σ (pow2 j) (x (pow2 j))
    series-σ zero = cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid q i) → refl })
      ∙ cong (σ 1) (sym generator)
    series-σ (suc j) = component-natural (suc h) (suc (h + h)) (λ a → ev (at a)) (z j)
      ∙ cong (sqClass (suc h) h) (series-σ j)
      ∙ suspend-square h h ≤-refl (x h) ∙ cong (σ (h + h)) (square h)
      where
      h : ℕ
      h = pow2 j

  identify : ∀ h (a : RP → K h) (b : Y → K (suc h))
    → tag (suc (h + h)) ST.∣ (λ w → pairing h (a (fst w)) (b (snd w))) ∣₂
      ≡ tag h (pull h fst ST.∣ a ∣₂) • tag (suc h) (pull (suc h) snd ST.∣ b ∣₂)
  identify zero a b = refl
  identify (suc h) a b = refl

module Test (k : ℕ) where
  open At k
  opaque
    project : ∀ w → pull m (g w) (u j m) ≡ σ d (x d)
    project w = series-σ (suc j)

    coefficient : ST.∣ coeff ∣₂ ≡ x h
    coefficient = isoFunInjective (equivToIso (σ h , σ-equiv h (pow2-positive j) (O 1))) _ _
      (sym (poles h (t (O 2)) (λ q → cong t (Iso.fun (enc 1) q)))
        ∙ cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid q i) → refl })
        ∙ series-σ j)

  b : Y → K (suc h)
  b a = t (ev (at a))
  D : H m X
  D = ST.∣ (λ w → correction (fst w) (snd w)) ∣₂

  product : tag m D ≡ tag h (pull h fst (x h)) • tag (suc h) (pull (suc h) snd ST.∣ b ∣₂)
  product = identify h coeff b ∙ cong (λ a → tag h (pull h fst a) • tag (suc h)
    (pull (suc h) snd ST.∣ b ∣₂)) coefficient
