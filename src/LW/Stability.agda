{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Stability where

open import Topology
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Sigma
open import Cubical.HITs.S1 using (S¹; base; loop) renaming (rec to circle)
open import Cubical.HITs.Susp.Base
open ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using
  (1ₖ; 1ₖ-⌣ₖ; EM→ΩEM+1-distr⌣ₖ0n)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_; 0ₕ; rUnitₕ; +ₕ-syntax)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G]; gen-HⁿSⁿ-raw)
open import LW.CohBase
open import LW.Steenrod.Base using (component; lineCup)
open import LW.TaggedLaws using (T-Cartan; Cartan-degree)
open import LW.StableAlgebra
open import LW.Division using (coefficient-u-shift; RP; u; coefficient; component-T)
open import LW.Coefficients using (line-as; SqH-zero-deg1)
open import Sphere.Suspension using (σ)

private
  variable W X : Type
  E = EM ℤ/2

total-suc-degree : (n : ℕ) → suc (suc (n +' n)) ≡ (suc n +' suc n)
total-suc-degree zero = Cartan-degree 1 zero
total-suc-degree (suc n) = Cartan-degree 1 (suc n)

opaque
  T-raise : (n : ℕ) (a : H 1 W) (b : H n W)
    → T (suc n) (raise n a b)
      ≡ subst (λ d → H d (RP × W)) (total-suc-degree n)
        (raise₂ (n +' n) (T 1 a) (T n b))
  T-raise zero = T-Cartan 1 zero
  T-raise (suc n) = T-Cartan 1 (suc n)

-- Cup with the generator of the circle realizes a loop in each fiber.
s-representative : S¹ → E 1
s-representative = fst (gen-HⁿSⁿ-raw ℤ/2Ring 1)

s : H 1 S¹
s = ∣ s-representative ∣₂

circle-suspend : ∀ n → E n → S¹ → E (suc n)
circle-suspend n y = circle (0ₖ (suc n)) (EM→ΩEM+1 n y)

circle-class : (n : ℕ) → H n W → H (suc n) (S¹ × W)
circle-class n = ST.map (λ f tw → circle-suspend n (f (snd tw)) (fst tw))

opaque
  cross : ∀ n (z : E n) t → circle-suspend n z t ≡ lineCup n (s-representative t) z
  cross zero z base = refl
  cross zero z (loop j) k = EM→ΩEM+1 0 (1ₖ-⌣ₖ {G'' = ℤ/2Ring} 0 z (~ k)) j
  cross (suc n) z base = refl
  cross (suc n) z (loop j) k =
    (cong (EM→ΩEM+1 (suc n)) (sym (1ₖ-⌣ₖ {G'' = ℤ/2Ring} (suc n) z))
     ∙ EM→ΩEM+1-distr⌣ₖ0n {G'' = ℤ/2Ring} n (1ₖ {G'' = ℤ/2Ring}) z) k j

  cross-formula : (n : ℕ) (x : H n W)
    → circle-class n x ≡ raise n (pullH 1 fst s) (pullH n snd x)
  cross-formula n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ (t , w) → cross n (f w) t)

  circle-one : (W : Type) → let a = pullH {W = S¹ × W} 1 fst s in
    T 1 a ≡ raise 1 u (pullH 1 snd a)
  circle-one W = let a = pullH {W = S¹ × W} 1 fst s in
    line-as a a (0ₕ 2) (SqH-zero-deg1 a) (sym (pull-cup 1 1 fst s s)
      ∙ cong (pullH 2 fst) (sym (snd (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 0 0) (cupH 1 1 s s))))
    ∙ rUnitₕ 2 (raise 1 u (pullH 1 snd a))

circle-coefficient : (n : ℕ) → H (suc n) (S¹ × W) → H n W
circle-coefficient n = ST.map (λ f w → ΩEM+1→EM-gen n (f (base , w))
  (λ j → f (loop j , w)))

opaque
  circle-coefficient-section : (n : ℕ) (x : H n W)
    → circle-coefficient n (circle-class n x) ≡ x
  circle-coefficient-section n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → ΩEM+1-gen→EM-0ₖ n (EM→ΩEM+1 n (f w))
      ∙ Iso.ret (Iso-EM-ΩEM+1 n) (f w))

post : ∀ n d → (E n → E d) → H n X → H d X
post n d F = ST.map (λ f x → F (f x))

opaque
  poles : ∀ d (z : E (suc d)) (l : X → z ≡ z)
    → ST.∣ suspFun↑ z l ∣₂ ≡ σ d ST.∣ (λ x → ΩEM+1→EM-gen d z (l x)) ∣₂
  poles d = EM→Prop ℤ/2 d (λ _ → isPropΠ λ _ → squash₂ _ _) λ l →
    cong ∣_∣₂ (cong (suspFun↑ (0ₖ (suc d))) (funExt λ x →
      sym (cong (EM→ΩEM+1 d) (ΩEM+1-gen→EM-0ₖ d (l x)) ∙ Iso.sec (Iso-EM-ΩEM+1 d) (l x))))

-- Reading loops gives additivity and compatibility with suspension even in degree zero.
module Loop (n d : ℕ) (F : E (suc n) → E (suc d)) where
  read : H n X → H d X
  read x = circle-coefficient d (post (suc n) (suc d) F (circle-class n x))

  opaque
    add : (x y : H n X) → read (x +[ n ]ₕ y) ≡ read x +[ d ]ₕ read y
    add = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ f g → cong ST.∣_∣₂ (funExt λ w →
      cong (ΩEM+1→EM-gen d (F (0ₖ (suc n))))
        (cong (cong F) (EM→ΩEM+1-hom n (f w) (g w))
          ∙ cong-∙ F (EM→ΩEM+1 n (f w)) (EM→ΩEM+1 n (g w)))
      ∙ ΩEM+1→EM-gen-hom d (F (0ₖ (suc n)))
          (cong F (EM→ΩEM+1 n (f w))) (cong F (EM→ΩEM+1 n (g w))))

    susp : (x : H n X) → post (suc n) (suc d) F (σ n x)
      ≡ σ d (read x)
    susp = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid x j) → refl })
      ∙ poles d (F (0ₖ (suc n))) (λ x → cong F (EM→ΩEM+1 n (f x)))

-- Crossing with the circle generator shifts the output degree from d to d+1.
module _ (n d : ℕ) (p : d ≤ n +' n) where
  private
    module L = Loop n d (component (suc n) (suc d))

  opaque
    loop-component : (x : H n X) → L.read x ≡ componentH n d x
    loop-component {X} x = cong (circle-coefficient d)
      (sym (component-T (suc n) (suc d) (circle-class n x))
      ∙ cong (coefficient _ _)
          (cong (T (suc n)) (cross-formula n x) ∙ T-raise n a b
            ∙ cong (subst (λ j → H j (RP × (S¹ × X))) (total-suc-degree n))
                (cong (λ t → raise₂ N t (T n b)) (circle-one X)
                  ∙ raise-assoc N u (pullH 1 snd a) (T n b)))
      ∙ sym (λ i → coefficient (total-suc-degree n i) (suc d)
          (subst-filler (λ j → H j (RP × (S¹ × X))) (total-suc-degree n)
            (raise (suc N) u (raise N (pullH 1 snd a) (T n b))) i))
      ∙ coefficient-u-shift N d p a (T n b)
      ∙ cong (raise d a) (component-T n d b ∙ sym (component-natural n d snd x))
      ∙ sym (cross-formula d (componentH n d x)))
      ∙ circle-coefficient-section d (componentH n d x)
      where
      N : ℕ
      N = n +' n
      a : H 1 (S¹ × X)
      a = pullH 1 fst s
      b : H n (S¹ × X)
      b = pullH n snd x

  opaque
    additive : (x y : H n X) → componentH n d (x +[ n ]ₕ y)
      ≡ componentH n d x +[ d ]ₕ componentH n d y
    additive x y = sym (loop-component _) ∙ L.add x y
      ∙ cong₂ (λ a b → a +[ d ]ₕ b) (loop-component x) (loop-component y)

    stable : (x : H n X) → componentH (suc n) (suc d) (σ n x)
      ≡ σ d (componentH n d x)
    stable x = L.susp x ∙ cong (σ d) (loop-component x)
