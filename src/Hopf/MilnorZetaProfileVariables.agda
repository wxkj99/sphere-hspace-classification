{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileVariables where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using
  (ℕ; zero; suc; predℕ; +-zero; +-suc; ·-identityʳ; 0≡m·0)
  renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using
  (_≤_; ≤-refl; zero-≤; suc-≤-suc; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (toℕ<n)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map; replicate; lookup)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-lid)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation; compCommRingHom)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorZetaPrefix as Prefix
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialProfileScaling as Scaling
open import Hopf.MilnorFiniteProfiles using (unitVec)
open import Hopf.MilnorPolynomialProfiles using (atom-finite)
import Hopf.MilnorZetaActionSlices as Action

height : ∀ {N} → ℕ → Fin N → ℕ
height j fz = j
height j (fs i) = height (predℕ j) i

height-bound : ∀ {N} j (i : Fin N) → j ≤ height j i +ℕ toℕ i
height-bound j fz = subst (j ≤_) (sym (+-zero j)) ≤-refl
height-bound zero (fs i) = zero-≤
height-bound (suc j) (fs i) = subst (suc j ≤_) (sym (+-suc (height j i) (toℕ i)))
  (suc-≤-suc (height-bound j i))

height-active : ∀ {N} j (i : Fin N) → toℕ i ≤ j → height j i +ℕ toℕ i ≡ j
height-active j fz small = +-zero j
height-active zero (fs i) impossible = Empty.rec (¬-<-zero impossible)
height-active (suc j) (fs i) small = +-suc (height j i) (toℕ i)
  ∙ cong suc (height-active j i (pred-≤-pred small))

private
  scale-first : ∀ N r → Generators.scale r (1 ∷ replicate {n = N} 0) ≡ r ∷ replicate 0
  scale-first N zero = refl
  scale-first N (suc r) = cong ((1 ∷ replicate 0) +n-vec_) (scale-first N r)
    ∙ cong (suc r ∷_) (+n-vec-lid (replicate {n = N} 0))

  scale-prefix : ∀ {N} r (v : Vec ℕ N) → Generators.scale r (0 ∷ v) ≡ 0 ∷ Generators.scale r v
  scale-prefix zero v = refl
  scale-prefix (suc r) v = cong ((0 ∷ v) +n-vec_) (scale-prefix r v)

  lookup-map : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} {N} (f : A → B) (xs : Vec A N) i
    → lookup i (map f xs) ≡ f (lookup i xs)
  lookup-map f (x ∷ xs) fz = refl
  lookup-map f (x ∷ xs) (fs i) = lookup-map f xs i

  lookup-basis : ∀ {N} (i : Fin N) → lookup i (Generators.basis N) ≡ unitVec i
  lookup-basis fz = refl
  lookup-basis (fs i) = lookup-map (0 ∷_) (Generators.basis _) i ∙ cong (0 ∷_) (lookup-basis i)

scaled-unit : ∀ {N} j (i : Fin N)
  → Scaling.code j (unitVec i) ≡ Generators.scale (pow2 (height j i)) (unitVec i)
scaled-unit {suc N} j fz = cong₂ _∷_ (·-identityʳ (pow2 j)) (Scaling.code-zero N (predℕ j))
  ∙ sym (scale-first N (pow2 j))
scaled-unit j (fs i) = cong₂ _∷_ (sym (0≡m·0 (pow2 j))) (scaled-unit (predℕ j) i)
  ∙ sym (scale-prefix (pow2 (height (predℕ j) i)) (unitVec i))

module At (N : ℕ) where
  module A = Action.At N
  module P = A.P
  module Q = A.Z.Q
  module D = A.D
  module S = Scaling.At N
  open Exponentiation P.ring

  var : Fin N → P.P
  var i = P.monomial (unitVec i)

  profile : ℕ → P.P → P.P
  profile j p = Q.toZeta (S.profile j p)

  profileHom : ∀ j → CommRingHom P.ring P.ring
  profileHom j = compCommRingHom (S.profileHom j) Q.zetaHom

  totalHom : ∀ j → CommRingHom P.ring D.T.ring
  totalHom j = compCommRingHom (profileHom j) D.totalHom

  opaque
    lookup-variable : ∀ i → lookup i P.variables ≡ var i
    lookup-variable i = lookup-map P.monomial (Generators.basis N) i
      ∙ cong P.monomial (lookup-basis i)

    scaled-variable : ∀ j i → S.profile j (var i) ≡ var i ^ pow2 (height j i)
    scaled-variable j i = cong P.monomial (scaled-unit j i)
      ∙ sym (P.monomial-power (pow2 (height j i)) (unitVec i))

    generator : ∀ j i → profile j (var i) ≡ A.powered (height j i) (suc (toℕ i))
    generator j i = cong Q.toZeta (scaled-variable j i)
      ∙ Prefix.Natural.power Q.zetaHom (var i) (pow2 (height j i))
      ∙ cong (_^ pow2 (height j i))
        (cong Q.toZeta (cong P.monomial (sym (atom-finite (fs i)))))

    constant-generator : ∀ j i → A.T.slice 0 (D.total (profile j (var i)))
      ≡ profile j (var i)
    constant-generator j i = cong (λ p → A.T.slice 0 (D.total p)) (generator j i)
      ∙ A.constant (height j i) (suc (toℕ i)) (toℕ<n i) ∙ sym (generator j i)
