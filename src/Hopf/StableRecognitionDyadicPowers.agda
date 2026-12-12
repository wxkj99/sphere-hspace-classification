{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionDyadicPowers where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; T; pullH)
open import LW.AdemAlgebra using (raise)
open import LW.AdemHorner using (RP; uH)
open import Hopf.Dimensions using (pow2)
open import Hopf.GeometricAdemCartan using (T-one)
import Hopf.StableRecognitionCohomologyTotal as Total

module Frobenius (X : Type) where
  open Total.On X

  dyadic : ∀ h x y → power (pow2 h) (x ⊞ y)
    ≡ power (pow2 h) x ⊞ power (pow2 h) y
  dyadic zero x y = mul-unit (x ⊞ y)
    ∙ sym (cong₂ _⊞_ (mul-unit x) (mul-unit y))
  dyadic (suc h) x y = sym (power-add (pow2 h) (pow2 h) (x ⊞ y))
    ∙ cong₂ _⊗_ (dyadic h x y) (dyadic h x y)
    ∙ square-add (power (pow2 h) x) (power (pow2 h) y)
    ∙ cong₂ _⊞_ (power-add (pow2 h) (pow2 h) x) (power-add (pow2 h) (pow2 h) y)

-- Every square of a dyadic power is concentrated at its two endpoints.
-- The displayed identity is the actual total square before coefficient
-- extraction. It holds for every genuine degree-one class.
module At (X : Type) (a : H 1 X) where
  module A = Total.On X
  module B = Total.On (RP × X)
  module S = Total.TotalSquare X
  module P = Total.Pull {X = RP × X} snd
  x = A.embed a
  u = B.embed (uH {W = X})
  v = P.map x

  pow : (n : ℕ) → H n X
  pow zero = Cup.1ₕ {G'' = ℤ/2Ring}
  pow (suc n) = raise n a (pow n)

  normal : ∀ n → A.embed (pow n) ≡ A.power n x
  normal zero = refl
  normal (suc n) = cong A.forget (A.G.r1 n a (pow n))
    ∙ cong (x A.⊗_) (normal n)

  generator : S.map x ≡ (u B.⊗ v) B.⊞ (v B.⊗ v)
  generator = cong B.embed (T-one a) ∙ B.embed-add 2 _ _

  opaque
    formula : ∀ h → S.map (A.power (pow2 h) x)
      ≡ (B.power (pow2 h) u B.⊗ P.map (A.power (pow2 h) x))
        B.⊞ P.map (A.power (pow2 (suc h)) x)
    formula h = S.power (pow2 h) x
      ∙ cong (B.power (pow2 h)) generator
      ∙ Frobenius.dyadic (RP × X) h (u B.⊗ v) (v B.⊗ v)
      ∙ cong₂ B._⊞_ (B.power-product (pow2 h) u v) (B.power-product (pow2 h) v v)
      ∙ cong₂ B._⊞_
        (cong (B.power (pow2 h) u B.⊗_) (sym (P.power (pow2 h) x)))
        (B.power-add (pow2 h) (pow2 h) v ∙ sym (P.power (pow2 (suc h)) x))

    sparse : ∀ h → B.embed (T (pow2 h) (pow (pow2 h)))
      ≡ (B.power (pow2 h) u B.⊗ B.embed (pullH (pow2 h) snd (pow (pow2 h))))
        B.⊞ B.embed (pullH (pow2 (suc h)) snd (pow (pow2 (suc h))))
    sparse h = cong S.map (normal (pow2 h)) ∙ formula h
      ∙ cong₂ B._⊞_
        (cong (B.power (pow2 h) u B.⊗_) (sym (cong P.map (normal (pow2 h)))))
        (sym (cong P.map (normal (pow2 (suc h)))))
