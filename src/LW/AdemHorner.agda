{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemHorner where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ ; assocₕ ; commₕ)
open import Cubical.Algebra.AbGroup.Base using (move4)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using
  (RP→EM-ℤ/2-CharacIso ; +'-suc₁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohFinite
open import LW.CohKunneth
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.AdemAlgebra
open PlusBis

open import LW.AdemReconstruction public

private
  variable
    ℓ : Level
    W : Type ℓ

opaque
  eval-zero : (N : ℕ) → eval {W = W} N (zeros {W = W} N) ≡ 0ₕ N
  eval-zero zero = refl
  eval-zero (suc N) = cong (λ h → raise N uH h +ₕ 0ₕ (suc N)) (eval-zero N)
    ∙ cong (_+ₕ 0ₕ (suc N)) (raise-zero N uH)
    ∙ rUnitₕ (suc N) (0ₕ (suc N))

opaque
  eval-add : (n : ℕ) (a b : Coeffsˣ n W)
    → eval {W = W} n (plusCoeffs {W = W} n a b) ≡ eval n a +ₕ eval n b
  eval-add zero a b = pull-add zero snd a b
  eval-add (suc n) (a , x) (b , y) =
    cong₂ _+ₕ_
      (cong (raise n uH) (eval-add n a b) ∙ raise-add n uH (eval n a) (eval n b))
      (pull-add (suc n) snd x y)
    ∙ move4 (raise n uH (eval n a)) (raise n uH (eval n b))
        (pullH (suc n) snd x) (pullH (suc n) snd y) _+ₕ_ (assocₕ (suc n)) (commₕ (suc n))

constantCoeffs : (n : ℕ) → H n W → Coeffsˣ n W
constantCoeffs zero a = a
constantCoeffs {W = W} (suc n) a = zeros {W = W} n , a

opaque
  eval-constant : (n : ℕ) (a : H n W) → eval n (constantCoeffs n a) ≡ pullH n snd a
  eval-constant zero a = refl
  eval-constant (suc n) a = cong (λ z → raise n uH z +ₕ pullH (suc n) snd a) (eval-zero n)
    ∙ cong (_+ₕ pullH (suc n) snd a) (raise-zero n uH)
    ∙ lUnitₕ (suc n) (pullH (suc n) snd a)

module At {ℓ : Level} {W Z : Type ℓ} (f : Z → W) (u : H 1 Z) where
  evalAt : (n : ℕ) → Coeffsˣ n W → H n Z
  evalAt zero c = pullH zero f c
  evalAt (suc n) (c , a) = raise n u (evalAt n c) +ₕ pullH (suc n) f a

  opaque
    evalAt-zero : (n : ℕ) → evalAt n (zeros {W = W} n) ≡ 0ₕ n
    evalAt-zero zero = refl
    evalAt-zero (suc n) = cong (λ z → raise n u z +ₕ 0ₕ (suc n)) (evalAt-zero n)
      ∙ cong (_+ₕ 0ₕ (suc n)) (raise-zero n u)
      ∙ rUnitₕ (suc n) (0ₕ (suc n))

    evalAt-constant : (n : ℕ) (a : H n W)
      → evalAt n (constantCoeffs n a) ≡ pullH n f a
    evalAt-constant zero a = refl
    evalAt-constant (suc n) a = cong (λ z → raise n u z +ₕ pullH (suc n) f a) (evalAt-zero n)
      ∙ cong (_+ₕ pullH (suc n) f a) (raise-zero n u)
      ∙ lUnitₕ (suc n) (pullH (suc n) f a)

opaque
  pull-eval : {W Z : Type ℓ} (g : Z → RP × W) (n : ℕ) (c : Coeffsˣ n W)
    → pullH n g (eval n c) ≡ At.evalAt (λ z → snd (g z)) (pullH 1 g uH) n c
  pull-eval g zero c = pull-compose zero snd g c
  pull-eval g (suc n) (c , a) =
    pull-add (suc n) g (raise n uH (eval n c)) (pullH (suc n) snd a)
    ∙ cong₂ _+ₕ_
        (pull-raise n g uH (eval n c) ∙ cong (raise n (pullH 1 g uH)) (pull-eval g n c))
        (pull-compose (suc n) snd g a)
