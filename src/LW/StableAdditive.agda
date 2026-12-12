{-# OPTIONS --safe --lossy-unification #-}
open import Cubical.Foundations.Prelude
open import LW.AdemParameters using (ZeroOne ; Additive)

module LW.StableAdditive (z₁ : ZeroOne ℓ-zero) where

open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.S1
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (EM→ΩEM+1 ; EM→ΩEM+1-hom ; ΩEM+1→EM-gen ; ΩEM+1→EM-gen-hom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohCartan using (substH-β)
open import LW.Steenrod.Base using (Sq)
open import LW.StableCircle using
  (circle-class ; circle-suspend ; circle-coefficient ; circle-coefficient-section)
open import LW.StableStability z₁ using (circle-square)
open import Sphere.NatLemmas using (+'-suc')
open PlusBis

private
  variable
    W : Type₀

-- The pinch argument on representatives: concatenation represents the sum
-- of suspension loops, and postcomposition preserves concatenation. The
-- arbitrary-basepoint loop equivalence avoids choosing a normalization.
loop-map : (n d : ℕ) → (EM ℤ/2 (suc n) → EM ℤ/2 (suc d)) → EM ℤ/2 n → EM ℤ/2 d
loop-map n d F a = ΩEM+1→EM-gen d (F (0ₖ (suc n))) (cong F (EM→ΩEM+1 n a))

opaque
  loop-map-add : (n d : ℕ) (F : EM ℤ/2 (suc n) → EM ℤ/2 (suc d)) (a b : EM ℤ/2 n)
    → loop-map n d F (a +ₖ b) ≡ loop-map n d F a +ₖ loop-map n d F b
  loop-map-add n d F a b =
    cong (ΩEM+1→EM-gen d (F (0ₖ (suc n))))
      (cong (cong F) (EM→ΩEM+1-hom n a b)
        ∙ cong-∙ F (EM→ΩEM+1 n a) (EM→ΩEM+1 n b))
    ∙ ΩEM+1→EM-gen-hom d (F (0ₖ (suc n)))
        (cong F (EM→ΩEM+1 n a)) (cong F (EM→ΩEM+1 n b))

loop-class : (n d : ℕ) → (EM ℤ/2 (suc n) → EM ℤ/2 (suc d)) → H n W → H d W
loop-class n d F = ST.map (λ f w → loop-map n d F (f w))

postH : (n d : ℕ) → (EM ℤ/2 n → EM ℤ/2 d) → H n W → H d W
postH n d F = ST.map (λ f w → F (f w))

opaque
  loop-class-add : (n d : ℕ) (F : EM ℤ/2 (suc n) → EM ℤ/2 (suc d)) (a b : H n W)
    → loop-class n d F (a +ₕ b) ≡ loop-class n d F a +ₕ loop-class n d F b
  loop-class-add n d F = ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
    cong ∣_∣₂ (funExt λ w → loop-map-add n d F (f w) (g w))

  loop-class-circle : (n d : ℕ) (F : EM ℤ/2 (suc n) → EM ℤ/2 (suc d)) (x : H n W)
    → loop-class n d F x
      ≡ circle-coefficient d (postH (suc n) (suc d) F (circle-class n x))
  loop-class-circle n d F = ST.elim (λ _ → isSetPathImplicit) λ _ → refl

normalized-square : (n i : ℕ) → i ≤ n → EM ℤ/2 (suc n) → EM ℤ/2 (suc (i +' n))
normalized-square n i p a = subst (EM ℤ/2) (sym (+'-suc' i n))
  (Sq (suc n) i (≤-trans p (≤-suc ≤-refl)) a)

opaque
  normalized-square-class : (n i : ℕ) (p : i ≤ n) (x : H (suc n) W)
    → subst (λ j → H j W) (sym (+'-suc' i n))
        (SqH (suc n) i (≤-trans p (≤-suc ≤-refl)) x)
      ≡ postH (suc n) (suc (i +' n)) (normalized-square n i p) x
  normalized-square-class n i p = ST.elim (λ _ → isSetPathImplicit) λ f →
    substH-β (i +' suc n) (suc (i +' n)) (sym (+'-suc' i n))
      (λ w → Sq (suc n) i (≤-trans p (≤-suc ≤-refl)) (f w))

  -- Stability and integration over S¹ transfer the pinch equality down.
  -- This works in degree zero as well (the circle model of Susp(W₊)).
  loop-class-square : (n i : ℕ) (p : i ≤ n) (x : H n W)
    → loop-class n (i +' n) (normalized-square n i p) x ≡ SqH n i p x
  loop-class-square {W = W} n i p x =
    loop-class-circle n (i +' n) (normalized-square n i p) x
    ∙ cong (circle-coefficient (i +' n)) (sym (normalized-square-class n i p (circle-class n x)))
    ∙ cong (circle-coefficient (i +' n) ∘ subst (λ d → H d (S¹ × W)) (sym (+'-suc' i n)))
        (circle-square n i p x)
    ∙ cong (circle-coefficient (i +' n))
        (subst⁻Subst (λ d → H d (S¹ × W)) (+'-suc' i n) (circle-class (i +' n) (SqH n i p x)))
    ∙ circle-coefficient-section (i +' n) (SqH n i p x)

  additive : Additive ℓ-zero
  additive n i p y z = sym (loop-class-square n i p (y +[ n ]ₕ z))
    ∙ loop-class-add n (i +' n) (normalized-square n i p) y z
    ∙ cong₂ (_+ₕ_ {n = i +' n} {G = ℤ/2})
        (loop-class-square n i p y) (loop-class-square n i p z)
