{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Lattice.Witnesses where

-- At radius 4d²+1 one coordinate keeps a fixed sign throughout each pair of unit boxes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed.Base using (Pointed₀; ua∙)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (Susp; north; Bool≃Susp⊥; S¹≃SuspBool)
open import Cubical.Homotopy.HSpace using (HSpace; HSp)
open import Sphere.Lattice.Samples using (Sphere)
open import Sphere.Lattice.Sum
open import Sphere.Lattice.Table
open import Sphere.Lattice.Product

private
  canonical : ∀ n → Path Pointed₀ (S₊∙ (rank n)) (Sphere (sucD n) , north)
  canonical zeroD = ua∙ {A = S₊∙ 0} {B = Sphere (sucD zeroD) , north} Bool≃Susp⊥ refl
  canonical (sucD zeroD) = ua∙ {A = S₊∙ 1} {B = Susp (fst (S₊∙ 0)) , north} S¹≃SuspBool refl
    ∙ (λ i → Susp (fst (canonical zeroD i)) , north)
  canonical (sucD (sucD n)) i = Susp (fst (canonical (sucD n) i)) , north

opaque
  from-table : ∀ n (R : Rows n) → Table.Certificate n R → HSpace (S₊∙ (rank n))
  from-table n R c = subst HSpace (sym (canonical n))
    (HSp P.product P.left-unit P.right-unit P.coherence)
    where
    width : N
    width = weight (sucD n) ⊗ (two ⊗ (weight (sucD n) ⊗ two))
    module P = On R c width ≤-refl

private
  pattern ι₀ = first
  pattern ι₁ = next ι₀
  pattern ι₂ = next ι₁
  pattern ι₃ = next ι₂
  pattern ι₄ = next ι₃
  pattern ι₅ = next ι₄
  pattern ι₆ = next ι₅
  pattern ι₇ = next ι₆
  pattern p₀ = plus ,ᵇ ι₀
  pattern p₁ = plus ,ᵇ ι₁
  pattern m₁ = minus ,ᵇ ι₁
  pattern p₂ = plus ,ᵇ ι₂
  pattern m₂ = minus ,ᵇ ι₂
  pattern p₃ = plus ,ᵇ ι₃
  pattern m₃ = minus ,ᵇ ι₃
  pattern p₄ = plus ,ᵇ ι₄
  pattern m₄ = minus ,ᵇ ι₄
  pattern p₅ = plus ,ᵇ ι₅
  pattern m₅ = minus ,ᵇ ι₅
  pattern p₆ = plus ,ᵇ ι₆
  pattern m₆ = minus ,ᵇ ι₆
  pattern p₇ = plus ,ᵇ ι₇
  pattern m₇ = minus ,ᵇ ι₇

oneD three seven : Dim
oneD = sucD zeroD
three = sucD (sucD oneD)
seven = sucD (sucD (sucD (sucD three)))

-- Each list gives eᵢ y, with pⱼ = yⱼ and mⱼ = −yⱼ. The scalar row is implicit.

witness-0 : HSpace (S₊∙ 0)
witness-0 = from-table zeroD tt (Table.valid rfl (λ _ _ _ → rfl))

witness-1 : HSpace (S₊∙ 1)
witness-1 = from-table oneD ((m₁ ,ᵇ p₀ ,ᵇ tt) ,ᵇ tt) (Table.valid rfl (λ _ _ _ → rfl))

witness-3 : HSpace (S₊∙ 3)
witness-3 = from-table three
  ((m₁ ,ᵇ p₀ ,ᵇ m₃ ,ᵇ p₂ ,ᵇ tt) ,ᵇ
   (m₂ ,ᵇ p₃ ,ᵇ p₀ ,ᵇ m₁ ,ᵇ tt) ,ᵇ
   (m₃ ,ᵇ m₂ ,ᵇ p₁ ,ᵇ p₀ ,ᵇ tt) ,ᵇ
   tt)
  (Table.valid rfl (λ _ _ _ → rfl))

witness-7 : HSpace (S₊∙ 7)
witness-7 = from-table seven
  ((m₁ ,ᵇ p₀ ,ᵇ m₃ ,ᵇ p₂ ,ᵇ m₅ ,ᵇ p₄ ,ᵇ p₇ ,ᵇ m₆ ,ᵇ tt) ,ᵇ
   (m₂ ,ᵇ p₃ ,ᵇ p₀ ,ᵇ m₁ ,ᵇ m₆ ,ᵇ m₇ ,ᵇ p₄ ,ᵇ p₅ ,ᵇ tt) ,ᵇ
   (m₃ ,ᵇ m₂ ,ᵇ p₁ ,ᵇ p₀ ,ᵇ m₇ ,ᵇ p₆ ,ᵇ m₅ ,ᵇ p₄ ,ᵇ tt) ,ᵇ
   (m₄ ,ᵇ p₅ ,ᵇ p₆ ,ᵇ p₇ ,ᵇ p₀ ,ᵇ m₁ ,ᵇ m₂ ,ᵇ m₃ ,ᵇ tt) ,ᵇ
   (m₅ ,ᵇ m₄ ,ᵇ p₇ ,ᵇ m₆ ,ᵇ p₁ ,ᵇ p₀ ,ᵇ p₃ ,ᵇ m₂ ,ᵇ tt) ,ᵇ
   (m₆ ,ᵇ m₇ ,ᵇ m₄ ,ᵇ p₅ ,ᵇ p₂ ,ᵇ m₃ ,ᵇ p₀ ,ᵇ p₁ ,ᵇ tt) ,ᵇ
   (m₇ ,ᵇ p₆ ,ᵇ m₅ ,ᵇ m₄ ,ᵇ p₃ ,ᵇ p₂ ,ᵇ m₁ ,ᵇ p₀ ,ᵇ tt) ,ᵇ
   tt)
  (Table.valid rfl (λ _ _ _ → rfl))
