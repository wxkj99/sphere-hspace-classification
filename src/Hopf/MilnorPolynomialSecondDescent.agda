{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialSecondOrder as Second

private
  variable ℓ : Level
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

-- Image membership is a proposition because the coefficient map is
-- injective. Closure under the actual second-order product rule then
-- constructs a unique finite polynomial preimage, without a choice axiom.
module At (N : ℕ) (R : CommRing ℓ) where
  module L = Second.At N R
  module P = L.P
  module M = L.M
  module S = L.S
  open CommRingStr (snd R)
  open Exponentiation P.ring
  A = fst R

  module With (hom : CommRingHom P.ring R)
    (injective : ∀ p q → fst hom p ≡ fst hom q → p ≡ q)
    (g : P.P → A) (cross : P.P → P.P → A) (e : P.P → A)
    (laws : L.Laws g cross e)
    (base : P.P → P.P) (correction : P.P → P.P → P.P)
    (base-image : ∀ p → fst hom (base p) ≡ g p)
    (correction-image : ∀ p q → fst hom (correction p q) ≡ cross p q)
    (variables : ∀ i → Σ[ q ∈ P.P ] (fst hom q ≡ e (lookup i P.variables))) where
    private
      φ : P.P → A
      φ = fst hom
      module H = IsCommRingHom (snd hom)
      module E = L.Laws laws

      Image : A → Type ℓ
      Image b = Σ[ q ∈ P.P ] (φ q ≡ b)

      unique : ∀ b → isProp (Image b)
      unique b (p , hp) (q , hq) = Σ≡Prop (λ _ → is-set _ _)
        (injective p q (hp ∙ sym hq))

      zero-image : Image (e S.0r)
      zero-image = S.0r , H.pres0 ∙ sym E.at-zero

      one-image : Image (e S.1r)
      one-image = S.0r , H.pres0 ∙ sym E.at-one

      add-image : ∀ p q → Image (e p) → Image (e q) → Image (e (p S.+ q))
      add-image p q (a , ha) (b , hb) = (a S.+ b) ,
        H.pres+ a b ∙ cong₂ _+_ ha hb ∙ sym (E.additive p q)

      combination : P.P → P.P → P.P → P.P → P.P
      combination p q a b = ((base p S.· b) S.+ (base q S.· a)) S.+ correction p q

      combination-image : ∀ p q a b → φ (combination p q a b)
        ≡ (g p · φ b + g q · φ a) + cross p q
      combination-image p q a b = H.pres+ ((base p S.· b) S.+ (base q S.· a)) (correction p q)
        ∙ cong₂ _+_
          (H.pres+ (base p S.· b) (base q S.· a)
            ∙ cong₂ _+_
              (H.pres· (base p) b ∙ cong (_· φ b) (base-image p))
              (H.pres· (base q) a ∙ cong (_· φ a) (base-image q)))
          (correction-image p q)

      product-image : ∀ p q → Image (e p) → Image (e q) → Image (e (p S.· q))
      product-image p q (a , ha) (b , hb) = combination p q a b ,
        combination-image p q a b
          ∙ cong₂ (λ x y → (g p · y + g q · x) + cross p q) ha hb
          ∙ sym (E.product p q)

      power : ∀ n p → Image (e p) → Image (e (p ^ n))
      power zero p image = one-image
      power (suc n) p image = product-image p (p ^ n) image (power n p image)

      multiply : ∀ {n} (xs : Vec P.P n) (rs : Vec ℕ n)
        → (∀ i → Image (e (lookup i xs))) → Image (e (M.value xs rs))
      multiply [] [] images = one-image
      multiply (x ∷ xs) (r ∷ rs) images = product-image (x ^ r) (M.value xs rs)
        (power r x (images fz)) (multiply xs rs (λ i → images (fs i)))

      monomial : ∀ rs → Image (e (P.monomial rs))
      monomial rs = subst Image (cong e (P.variables-product rs))
        (multiply P.variables rs variables)

    opaque
      witness : ∀ p → Σ[ q ∈ P.P ] (φ q ≡ e p)
      witness = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
        (λ p → Image (e p)) (λ p → unique (e p)) zero-image
        (λ rs → ℤ/2-elim
          (subst Image (sym (cong e (DS.base-neutral rs))) zero-image)
          (monomial rs))
        (λ {p} {q} hp hq → add-image p q hp hq)

      raw : P.P → P.P
      raw p = fst (witness p)

      image : ∀ p → φ (raw p) ≡ e p
      image p = snd (witness p)

    module Q = Second.At N P.ring

    opaque
      at-zero : raw S.0r ≡ S.0r
      at-zero = injective _ _ (image S.0r ∙ E.at-zero ∙ sym H.pres0)

      at-one : raw S.1r ≡ S.0r
      at-one = injective _ _ (image S.1r ∙ E.at-one ∙ sym H.pres0)

      additive : ∀ p q → raw (p S.+ q) ≡ raw p S.+ raw q
      additive p q = injective _ _ (image (p S.+ q) ∙ E.additive p q
        ∙ sym (H.pres+ (raw p) (raw q) ∙ cong₂ _+_ (image p) (image q)))

      product : ∀ p q → raw (p S.· q)
        ≡ ((base p S.· raw q) S.+ (base q S.· raw p)) S.+ correction p q
      product p q = injective _ _ (image (p S.· q) ∙ E.product p q
        ∙ sym (combination-image p q (raw p) (raw q)
          ∙ cong₂ (λ x y → (g p · y + g q · x) + cross p q) (image p) (image q)))

      on-image : ∀ p q → φ q ≡ e p → raw p ≡ q
      on-image p q same = injective _ _ (image p ∙ sym same)

    raw-laws : Q.Laws base correction raw
    Q.Laws.at-zero raw-laws = at-zero
    Q.Laws.at-one raw-laws = at-one
    Q.Laws.additive raw-laws = additive
    Q.Laws.product raw-laws = product
