{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialProfileEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (fromℕ'; toFromId')
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Hopf.MilnorDyadicTrajectories using (Bounded)
open import Hopf.MilnorFiniteProfiles using (unitVec)
open import Hopf.MilnorPolynomialProfiles using (atom; atom-zero; atom-finite; profile-bounded)
import Hopf.MilnorPolynomialProfiles as Profiles
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialSubstitution as Evaluation
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialExtensionality as Ext

private
  variable ℓ : Level

generate : ∀ {A : Type ℓ} → (N : ℕ) → (ℕ → A) → V.Vec A N
generate zero f = V.[]
generate (suc N) f = f 0 V.∷ generate N (λ i → f (suc i))

generate-at : ∀ {A : Type ℓ} {N} (f : ℕ → A) (i : Fin N) → V.lookup i (generate N f) ≡ f (toℕ i)
generate-at f fz = refl
generate-at f (fs i) = generate-at (λ k → f (suc k)) i

module Values (R : CommRing ℓ) where
  open CommRingStr (snd R)
  module M = Evaluation.Product R

  unit-value : ∀ {N} (xs : V.Vec (fst R) N) i → M.value xs (unitVec i) ≡ V.lookup i xs
  unit-value (x V.∷ xs) fz = cong₂ _·_ (·IdR x) (M.zero-value xs) ∙ ·IdR x
  unit-value (x V.∷ xs) (fs i) = ·IdL (M.value xs (unitVec i)) ∙ unit-value xs i

  product : (ℕ → fst R) → List ℕ → fst R
  product f [] = 1r
  product f (c ∷ cs) = f c · product f cs

module At (R : CommRing ℓ) (constants : CommRingHom ℤ/2CommRing R)
  (N : ℕ) (f : ℕ → fst R) (f0 : f 0 ≡ CommRingStr.1r (snd R)) where
  open CommRingStr (snd R)
  open Polynomial.At N using (P; Mon; monomial; profile)
  module M = Evaluation.Product R
  module Vals = Values R
  images = generate N (λ c → f (suc c))
  module E = Evaluation.Evaluate R constants N images
  open E public using (evaluate; hom)

  atom-value : ∀ c → c ≤ N → M.value images (atom N c) ≡ f c
  atom-value zero small = cong (M.value images) (atom-zero N) ∙ M.zero-value images ∙ sym f0
  atom-value (suc c) small = cong (M.value images)
    (sym (cong (λ n → atom N (suc n)) (toFromId' N c small)) ∙ atom-finite (fs i))
    ∙ Vals.unit-value images i ∙ generate-at (λ c → f (suc c)) i
    ∙ cong (λ c → f (suc c)) (toFromId' N c small)
    where i = fromℕ' N c small

  on-atom : ∀ c small → evaluate (monomial (atom N c)) ≡ f c
  on-atom c small = Generators.Images.on-monomial R constants N images (atom N c) ∙ atom-value c small

  on-profile : ∀ cs → Bounded N cs → evaluate (Profiles.At.encoded N cs) ≡ Vals.product f cs
  on-profile [] small = E.one
  on-profile (c ∷ cs) (small , rest) = E.product (monomial (atom N c)) (Profiles.At.encoded N cs)
    ∙ cong₂ _·_ (on-atom c small) (on-profile cs rest)

  opaque
    on-monomial : ∀ rs → evaluate (monomial rs) ≡ Vals.product f (profile rs)
    on-monomial rs = cong evaluate (sym (Ext.At.canonical N rs)) ∙ on-profile (profile rs) (profile-bounded rs)
