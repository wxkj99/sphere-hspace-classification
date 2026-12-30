{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Deloop.Projective where

open import Topology
open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; lUnit)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.HITs.S1.Base
open ST
open import LW.Steenrod.Base using (line-base; line-zero) renaming (lineEquiv to U; lineCup to cup)
open import LW.CohBase
open import LW.Division using (RP) renaming (value to origin)
open import LW.StableAlgebra using (raise)
open import LW.Stability
open import Hopf.Deloop.Base
open import Hopf.Projective.Powers using (timesAlong; times; module Over)

private
  variable X : Type

  diagonal : (h : S¹ → S¹ → X) (z : X) → (∀ t → h t base ≡ z)
    → ∀ t → h t t ≡ h base t
  diagonal h z p base = refl
  diagonal h z p (loop i) j =
    (cong₂Funct h loop loop ∙ cong (_∙ cong (h base) loop) q
      ∙ sym (lUnit (cong (h base) loop))) j i
    where
    q : cong (λ t → h t base) loop ≡ refl
    q = transport (λ k → (λ l → p (loop l) (~ k)) ≡ refl) refl

  family : ∀ m n → (X → RP) → (RP → Map m n) → H m X → H n X
  family m n f F = ST.map (λ g w → fst (F (f w)) (g w))

  module Divide (m n : ℕ) (F : RP → Map (suc m) (suc n)) where
    value : K m → Map 1 (suc n)
    value z .fst t = fst (F t) (cup m t z)
    value z .snd = cong (fst (F (O 1))) (line-base m z) ∙ snd (F (O 1))

    G : RP → Map m n
    G t .fst z = invEq (U n) (value z) t
    G t .snd = funExt⁻ (cong (invEq (U n)) (→∙Homogeneous≡ (isHomogeneousEM (suc n))
      (funExt λ v → cong (fst (F v)) (line-zero m v) ∙ snd (F v) ∙ sym (line-zero n v)))
      ∙ retEq (U n) (λ _ → O n)) t

    law : ∀ t z → cup n t (fst (G t) z) ≡ fst (F t) (cup m t z)
    law t z = cong (λ a → fst a t) (secEq (U n) (value z))

    factor : (f : X → RP) (a : H m X) → family (suc m) (suc n) f F (raise m ∣ f ∣₂ a)
      ≡ raise n ∣ f ∣₂ (family m n f G a)
    factor f = ST.elim (λ _ → isSetPathImplicit) λ g →
      cong ∣_∣₂ (funExt λ w → sym (law (f w) (g w)))

    at-base : ∣ fst (G (O 1)) ∣₂ ≡ ∣ fst (down m n (fst (F (O 1)))) ∣₂
    at-base = sym (circle-coefficient-section n ∣ fst (G (O 1)) ∣₂)
      ∙ cong (circle-coefficient n) (cong ∣_∣₂ (funExt λ (t , z) →
          cross n (fst (G (O 1)) z) t
          ∙ sym (diagonal (λ a b → cup n (v b) (fst (G (v a)) z)) (O (suc n))
            (λ a → line-base n (fst (G (v a)) z)) t)
          ∙ law (v t) z ∙ cong (fst (F (v t))) (sym (cross m z t))
          ∙ diagonal (λ a b → fst (F (v a)) (circle-suspend m z b)) (O (suc n))
            (λ a → snd (F (v a))) t))
      where v = s-representative

-- After division by uᵏ, restriction to u = 0 gives the k-fold loop of the operation.
quotient : ∀ k m n → (RP → Map (k + m) (k + n)) → RP → Map m n
quotient zero m n F = F
quotient (suc k) m n F = quotient k m n (Divide.G (k + m) (k + n) F)

opaque
  factor : ∀ k m n F (f : X → RP) (a : H m X) →
    family (k + m) (k + n) f F (timesAlong k m f a)
      ≡ timesAlong k n f (family m n f (quotient k m n F) a)
  factor zero m n F f a = refl
  factor (suc k) m n F f a = Divide.factor (k + m) (k + n) F f (timesAlong k m f a)
    ∙ cong (raise (k + n) ∣ f ∣₂) (factor k m n (Divide.G (k + m) (k + n) F) f a)

  base-law : ∀ k m n F → ∣ fst (quotient k m n F (O 1)) ∣₂ ≡ ∣ loops k m n (fst (F (O 1))) ∣₂
  base-law zero m n F = refl
  base-law (suc k) m n F = base-law k m n (Divide.G (k + m) (k + n) F)
    ∙ cong (ST.map (loops k m n)) (Divide.at-base (k + m) (k + n) F)

  -- Cancel the same leading power on both sides before restricting.
  leading : ∀ k m n (F : Map (k + m) (k + n)) (x : H m X) (w : H n (RP × X))
    → post (k + m) (k + n) (fst F) (times k m (pullH m snd x)) ≡ times k n w
    → origin n w ≡ post m n (loops k m n (fst F)) x
  leading {X} k m n F = ST.elim (λ _ → isSetΠ λ _ → isSetΠ λ _ → isSetPathImplicit)
    λ f w p → cong (origin n) (Over.divide X k n w
      ∣ (λ z → fst (quotient k m n (λ _ → F) (fst z)) (f (snd z))) ∣₂
      (sym p ∙ factor k m n (λ _ → F) fst ∣ (λ z → f (snd z)) ∣₂))
      ∙ cong (pullH n f) (base-law k m n (λ _ → F))
