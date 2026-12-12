{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanLowGap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.GeometricAdemExpansion using (square)
open import Hopf.GeometricAdemPolynomial using (module Rows)
import Hopf.CartanLinearCoefficient as Coefficient
import Hopf.CartanProductCoefficient as Product

opaque
  cross-degree : ∀ a b i j → (a + i) +' (b + j) ≡ (a +' b) + (i + j)
  cross-degree a b i j = +'≡+ (a + i) (b + j)
    ∙ sym (+-assoc a i (b + j))
    ∙ cong (a +_) (+-assoc i b j ∙ cong (_+ j) (+-comm i b) ∙ sym (+-assoc b i j))
    ∙ +-assoc a b (i + j) ∙ cong (_+ (i + j)) (sym (+'≡+ a b))

-- If both factors have no positive squares below a, their cup product
-- has the same gap. The proof uses the geometric total Cartan formula,
-- with every finite coefficient and degree comparison checked explicitly.
module At (W : Type) (a : ℕ) (x y : H a W)
  (gap-x : ∀ i → 0 < i → i < a → square a i x ≡ zeroH (a + i))
  (gap-y : ∀ i → 0 < i → i < a → square a i y ≡ zeroH (a + i)) where

  module Degree (r : ℕ) (positive : 0 < r) (short : r < a) where
    b = a +' a
    D = b + r
    module C = Coefficient.At W D
    open Rows {W} D

    term : ℕ → ℕ → H D W
    term i j = C.base ((a + i) +' (a + j))
      (cupH (a + i) (a + j) (square a i x) (square a j y))

    private
      bound : r ≤ b
      bound = ≤-trans (<-weaken short)
        (subst (a ≤_) (sym (+'≡+ a a)) ≤SumLeft)

    opaque
      cup-zero : ∀ i j → i + j ≡ r
        → cupH (a + i) (a + j) (square a i x) (square a j y)
        ≡ zeroH ((a + i) +' (a + j))
      cup-zero zero zero path = Empty.rec (¬-<-zero (subst (0 <_) (sym path) positive))
      cup-zero zero (suc j) path =
        cong (cupH (a + 0) (a + suc j) (square a 0 x))
          (gap-y (suc j) zero-<suc (subst (_< a) (sym path) short))
        ∙ Cup.⌣-0ₕ {G'' = ℤ/2Ring} (a + 0) (a + suc j) (square a 0 x)
      cup-zero (suc i) j path =
        cong (λ v → cupH (a + suc i) (a + j) v (square a j y))
          (gap-x (suc i) zero-<suc
            (≤<-trans (subst (suc i ≤_) path ≤SumLeft) short))
        ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} (a + suc i) (a + j) (square a j y)

      column-zero : ∀ i j → term i j ≡ z
      column-zero i j = choose (discreteℕ ((a + i) +' (a + j)) D)
        where
        choose : Dec (((a + i) +' (a + j)) ≡ D) → term i j ≡ z
        choose (no ne) = C.miss ((a + i) +' (a + j)) ne _
        choose (yes path) = cong (C.base ((a + i) +' (a + j)))
            (cup-zero i j (inj-m+ {m = b} (sym (cross-degree a a i j) ∙ path)))
          ∙ C.base-zero ((a + i) +' (a + j))

      vanishes : square b r (cupH a a x y) ≡ zeroH D
      vanishes = sym (Coefficient.Extract.coefficient W b r bound (cupH a a x y))
        ∙ Product.At.Product.cartan W D a a x y
        ∙ sum-path a (λ i _ → sum-path a (λ j _ → column-zero i j) ∙ sum-zero a)
        ∙ sum-zero a
