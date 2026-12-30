{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module LW.Division where

-- Write A = u·B + a on RP × W. Restriction to the basepoint gives a.
-- The inverse of pointed cup with u recovers B from A − a.
open import Topology
open ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (_+ₕ_; 0ₕ; rUnitₕ; lUnitₕ; assocₕ; commₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using
  (RP→Charac₀)
open import Cubical.Algebra.AbGroup.Base using (move4)
open import LW.Steenrod.Base using (digit; top-digit; next-digit) renaming (stepRP to step)
open import LW.CohBase
open import LW.StableAlgebra

private
  variable
    ℓ : Level
    W : Type ℓ
  E = EM ℤ/2

RP = E 1

u : H 1 (RP × W)
u = ∣ fst ∣₂

value : ∀ n → H n (RP × W) → H n W
value n = pullH n (λ w → 0ₖ {G = ℤ/2} 1 , w)

prefix : ∀ n → H (suc n) (RP × W) → H n (RP × W)
prefix n = ST.map λ f (t , w) → fst (Iso.fun (step n) (λ s → f (s , w))) t

join : ∀ n → H n (RP × W) → H (suc n) W → H (suc n) (RP × W)
join n b a = raise n u b +ₕ pullH (suc n) snd a

opaque
  ground : (x : H 0 (RP × W)) → x ≡ pullH 0 snd (value 0 x)
  ground = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ (t , w) → sym (funExt⁻ (Iso.ret RP→Charac₀ (λ s → f (s , w))) t))

  split-step : ∀ n (x : H (suc n) (RP × W)) → x ≡ join n (prefix n x) (value (suc n) x)
  split-step n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ (t , w) → sym (funExt⁻ (Iso.ret (step n) (λ s → f (s , w))) t))

  divide : ∀ n (b : H n (RP × W)) a → Path (H n (RP × W) × H (suc n) W)
    (prefix n (join n b a) , value (suc n) (join n b a)) (b , a)
  divide n = ST.elim2 (λ _ _ → isProp→isSet (isSet× squash₂ squash₂ _ _)) λ b a →
    (λ i → (∣ (λ (t , w) → fst (Iso.sec (step n) ((λ s → b (s , w)) , a w) i) t) ∣₂
            , ∣ (λ w → snd (Iso.sec (step n) ((λ s → b (s , w)) , a w) i)) ∣₂))

  shift : ∀ n (b : H n (RP × W)) → Path (H n (RP × W) × H (suc n) W)
    (prefix n (raise n u b) , value (suc n) (raise n u b)) (b , 0ₕ (suc n))
  shift n b = cong (λ h → prefix n h , value (suc n) h) (sym (rUnitₕ (suc n) _))
    ∙ divide n b (0ₕ (suc n))

  constant : ∀ n (a : H (suc n) W) → prefix n (pullH (suc n) snd a) ≡ 0ₕ n
  constant n a = cong (prefix n) (sym (lUnitₕ (suc n) _) ∙ cong (_+ₕ pullH (suc n) snd a)
    (sym (raise-zero n u))) ∙ cong fst (divide n (0ₕ n) a)

  linear : ∀ n (x y : H (suc n) (RP × W)) → prefix n (x +ₕ y) ≡ prefix n x +ₕ prefix n y
  linear n x y = cong (prefix n) (cong₂ _+ₕ_ (split-step n x) (split-step n y)
    ∙ move4 _ _ _ _ _+ₕ_ (assocₕ (suc n)) (commₕ (suc n))
    ∙ sym (cong₂ _+ₕ_ (raise-add n u (prefix n x) (prefix n y))
        (pull-add (suc n) snd (value _ x) (value _ y))))
    ∙ cong fst (divide n (prefix n x +ₕ prefix n y) (value _ x +ₕ value _ y))

coefficient : ∀ N d → H N (RP × W) → H d W
coefficient N d = ST.map λ f w → digit N d (λ t → f (t , w))

component-T : ∀ n d (x : H n W) →
  coefficient (n +' n) d (T n x) ≡ componentH n d x
component-T n d = ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)

opaque
  last : ∀ n (x : H n (RP × W)) → coefficient n n x ≡ value n x
  last n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → top-digit n (λ t → f (t , w)))

  peel : ∀ n d → d ≤ n → (x : H (suc n) (RP × W)) →
    coefficient (suc n) d x ≡ coefficient n d (prefix n x)
  peel n d p = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → next-digit n d p (λ t → f (t , w)))

  prefix-raise : ∀ n (a : H 1 W) x →
    prefix (suc n) (raise (suc n) (pullH 1 snd a) x) ≡ raise n (pullH 1 snd a) (prefix n x)
  prefix-raise {W = W} n a x = cong (prefix (suc n)) (cong (raise _ v) (split-step n x)
    ∙ raise-add _ v (raise n u b) (pullH _ snd c)
    ∙ cong₂ _+ₕ_ (raise-comm n v u b) (sym (pull-raise _ snd a c)))
    ∙ cong fst (divide (suc n) (raise n v b) (raise (suc n) a c))
    where
    v : H 1 (RP × W)
    v = pullH 1 snd a
    b : H n (RP × W)
    b = prefix n x
    c : H (suc n) W
    c = value (suc n) x

  strip : ∀ n d (p : d ≤ n) (h : H n (RP × W))
    → coefficient (suc n) d (raise n u h) ≡ coefficient n d h
  strip n d p h = peel n d p (raise n u h) ∙ cong (coefficient n d) (cong fst (shift n h))

  cancel : ∀ n (a b : H n (RP × W)) → raise n u a ≡ raise n u b → a ≡ b
  cancel n a b p = sym (cong fst (shift n a)) ∙ cong (prefix n) p ∙ cong fst (shift n b)

  value-constant : ∀ n (a : H n W) → value n (pullH n snd a) ≡ a
  value-constant n = ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)

  coefficient-u-shift : ∀ {ℓ} {W : Type ℓ} (n d : ℕ) (p : d ≤ n)
    (a : H 1 W) (h : H n (RP × W))
    → coefficient (suc (suc n)) (suc d) (raise (suc n) u (raise n (pullH 1 snd a) h))
      ≡ raise d a (coefficient n d h)
  coefficient-u-shift {ℓ} {W} n d (k , e) a h =
    strip _ _ (suc-≤-suc (k , e)) (raise n v h) ∙ subst Goal e (commute k) h
    where
    v : H 1 (RP × W)
    v = pullH 1 snd a
    Goal : ℕ → Type ℓ
    Goal m = (y : H m (RP × W)) →
      coefficient (suc m) (suc d) (raise m v y) ≡ raise d a (coefficient m d y)

    commute : ∀ j → Goal (j + d)
    commute zero y = last _ (raise d v y) ∙ pull-raise d (λ w → 0ₖ {G = ℤ/2} 1 , w) v y
      ∙ cong₂ (raise d) (value-constant 1 a) (sym (last d y))
    commute (suc j) y = peel (suc m) _ (suc-≤-suc (j , refl)) (raise (suc m) v y)
      ∙ cong (coefficient _ _) (prefix-raise m a y)
      ∙ commute j (prefix m y) ∙ cong (raise d a) (sym (peel m d (j , refl) y))
      where
      m : ℕ
      m = j + d
