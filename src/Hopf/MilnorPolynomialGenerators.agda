{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialGenerators where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; +-zero)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map; replicate; compMap)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly; PolyCommRing)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialSubstitution as Evaluation

private
  variable ℓ : Level
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

scale : ∀ {N} → ℕ → Vec ℕ N → Vec ℕ N
scale zero v = replicate 0
scale (suc r) v = v +n-vec scale r v

combine : ∀ {N M} → Vec (Vec ℕ N) M → Vec ℕ M → Vec ℕ N
combine [] [] = replicate 0
combine (v ∷ vs) (r ∷ rs) = scale r v +n-vec combine vs rs

basis : ∀ N → Vec (Vec ℕ N) N
basis zero = []
basis (suc N) = (1 ∷ replicate 0) ∷ map (0 ∷_) (basis N)

private
  scale-unit : ∀ N r → scale r (1 ∷ replicate {n = N} 0) ≡ r ∷ replicate 0
  scale-unit N zero = refl
  scale-unit N (suc r) = cong ((1 ∷ replicate 0) +n-vec_) (scale-unit N r)
    ∙ cong (suc r ∷_) (+n-vec-lid (replicate 0))

  scale-prefix : ∀ {N} r (v : Vec ℕ N) → scale r (0 ∷ v) ≡ 0 ∷ scale r v
  scale-prefix zero v = refl
  scale-prefix (suc r) v = cong ((0 ∷ v) +n-vec_) (scale-prefix r v)

  combine-prefix : ∀ {N M} (vs : Vec (Vec ℕ N) M) rs
    → combine (map (0 ∷_) vs) rs ≡ 0 ∷ combine vs rs
  combine-prefix [] [] = refl
  combine-prefix (v ∷ vs) (r ∷ rs) = cong₂ _+n-vec_ (scale-prefix r v) (combine-prefix vs rs)

basis-combine : ∀ {N} (rs : Vec ℕ N) → combine (basis N) rs ≡ rs
basis-combine [] = refl
basis-combine {suc N} (r ∷ rs) = cong₂ _+n-vec_ (scale-unit N r)
  (combine-prefix (basis N) rs ∙ cong (0 ∷_) (basis-combine rs))
  ∙ cong₂ _∷_ (+-zero r) (+n-vec-lid rs)

module Values (R : CommRing ℓ) where
  open CommRingStr (snd R)
  module M = Evaluation.Product R
  open Exponentiation R

  basis-values : ∀ {N} (xs : Vec (fst R) N) → map (M.value xs) (basis N) ≡ xs
  basis-values [] = refl
  basis-values {suc N} (x ∷ xs) = cong₂ _∷_
    (cong₂ _·_ (·IdR x) (M.zero-value xs) ∙ ·IdR x)
    (sym (compMap (M.value (x ∷ xs)) (0 ∷_) (basis N))
      ∙ cong (λ f → map f (basis N)) (funExt λ v → ·IdL (M.value xs v))
      ∙ basis-values xs)

module At (N : ℕ) where
  P = Poly ℤ/2CommRing N
  ring = PolyCommRing ℤ/2CommRing N
  open CommRingStr (snd ring)
  module M = Evaluation.Product ring
  open Exponentiation ring

  monomial : Vec ℕ N → P
  monomial v = DS.base v F.1r
  constant : C → P
  constant c = DS.base (replicate 0) c

  constants : CommRingHom ℤ/2CommRing ring
  fst constants = constant
  snd constants = makeIsCommRingHom refl
    (λ a b → sym (DS.base-add (replicate 0) a b))
    (λ a b → sym (cong (λ v → DS.base v (a F.· b)) (+n-vec-lid (replicate 0))))

  variables : Vec P N
  variables = map monomial (basis N)

  monomial-power : ∀ r v → monomial v ^ r ≡ monomial (scale r v)
  monomial-power zero v = refl
  monomial-power (suc r) v = cong (monomial v ·_) (monomial-power r v)

  monomial-product : ∀ {M} (vs : Vec (Vec ℕ N) M) rs
    → M.value (map monomial vs) rs ≡ monomial (combine vs rs)
  monomial-product [] [] = refl
  monomial-product (v ∷ vs) (r ∷ rs) = cong₂ _·_ (monomial-power r v) (monomial-product vs rs)

  variables-product : ∀ rs → M.value variables rs ≡ monomial rs
  variables-product rs = monomial-product (basis N) rs ∙ cong monomial (basis-combine rs)

  substitute : Vec P N → P → P
  substitute images = Evaluation.Evaluate.evaluate ring constants N images

  substitution : ∀ images → CommRingHom ring ring
  substitution images = Evaluation.Evaluate.hom ring constants N images

  substitute-constant : ∀ images c → substitute images (constant c) ≡ constant c
  substitute-constant images c = cong (constant c ·_) (M.zero-value images) ∙ ·IdR (constant c)

  opaque
    identity : ∀ p → substitute variables p ≡ p
    identity = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → substitute variables p ≡ p) (λ _ → is-set _ _) refl
      (λ rs a → cong (constant a ·_) (variables-product rs)
        ∙ cong₂ DS.base (+n-vec-lid rs) (F.·IdR a))
      (λ p q → cong₂ _+_ p q)

module Images (R : CommRing ℓ) (constants : CommRingHom ℤ/2CommRing R)
  (N : ℕ) (images : Vec (fst R) N) where
  module A = At N
  module E = Evaluation.Evaluate R constants N images
  module M = Evaluation.Product R
  open CommRingStr (snd R)

  on-monomial : ∀ v → E.evaluate (A.monomial v) ≡ M.value images v
  on-monomial v = cong (_· M.value images v) (IsCommRingHom.pres1 (snd constants)) ∙ ·IdL (M.value images v)

  on-variables : map E.evaluate A.variables ≡ images
  on-variables = sym (compMap E.evaluate A.monomial (basis N))
    ∙ cong (λ f → map f (basis N)) (funExt on-monomial)
    ∙ Values.basis-values R images
