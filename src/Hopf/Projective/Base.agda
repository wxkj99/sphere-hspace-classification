{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Base where

open import Cohomology public
import Cubical.HITs.Truncation as Tr
open import Connectivity public using (lower-connectivity)
open import Sphere.Suspension public using (σ; σ-pull; σ-zero; σ-add; σ-equiv; σ-reflect)
open import LW.CohBase public using (cupH; SqH-top)
open import LW.Division public using (RP)
open import LW.StableAlgebra public using (pull-cup; pull-add; pull-compose)
open import Hopf.ModTwo public using (module Linear)
open import Hopf.Dimensions public using (pow2; pow2-positive)
open import Hopf.Grading public using (module Gr)
open import Hopf.Squares public using (sqClass; suspend-square)

Loop : ℕ → Type
Loop n = O n ≡ O n

enc : ∀ n → Iso (K n) (Loop (suc n))
enc = Iso-EM-ΩEM+1

apply : ∀ {X : Type} m n → H m X → H n (K m) → H n X
apply m n x θ = ST.rec ST.squash₂ (λ f → pull n f θ) x

path : ∀ m → 1 ≤ m → (x : K m) → PT.∥ x ≡ O m ∥₁
path m pos x = Iso.inv Tr.propTruncTrunc1Iso
  (fst (isConnectedPath 1 (lower-connectivity (suc-≤-suc pos) (isConnectedEM m)) x (O m)))

const-zero : ∀ {X Y : Type} n → 1 ≤ n → (y : Y) (a : H n Y)
  → pull n (λ (_ : X) → y) a ≡ zeroH n
const-zero n pos y = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
  PT.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (funExt λ _ → p)) (path n pos (f y))

pull-id : ∀ {X : Type} n (a : H n X) → pull n (λ z → z) a ≡ a
pull-id n = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
