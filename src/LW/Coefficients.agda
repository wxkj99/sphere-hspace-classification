{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Coefficients where

open import Topology
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_; 0ₕ; rUnitₕ; lUnitₕ; assocₕ; subst-EM-0ₖ)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rCancelₖ)
open import LW.Cover using (mark)
open import LW.Steenrod.Base using (component; digit; high-digit; lineEquiv; line-zero; norm; origin)
open import LW.CohBase
open import LW.StableAlgebra
open import LW.Division using
  (RP; u; value; ground; split-step; join; prefix; last; peel; coefficient; component-T; cancel)

private
  opaque
    unfolding digit
    digit-zero : ∀ N d → digit N d (λ _ → 0ₖ N) ≡ 0ₖ d
    digit-zero N d with discreteℕ N d
    ... | yes e = subst-EM-0ₖ {G = ℤ/2} e
    digit-zero zero d | no _ = refl
    digit-zero (suc N) d | no _ = cong (digit N d)
      (cong (invEq (lineEquiv N)) (→∙Homogeneous≡ (isHomogeneousEM (suc N))
        (funExt λ t → rCancelₖ (suc N) (0ₖ (suc N)) ∙ sym (line-zero N t)))
        ∙ retEq (lineEquiv N) (λ _ → 0ₖ N))
      ∙ digit-zero N d

  component-zero : ∀ n d → component n d (0ₖ n) ≡ 0ₖ d
  component-zero n d = cong (digit (n +' n) d) (funExt λ x → origin x n) ∙ digit-zero (n +' n) d

opaque
  vanish : ∀ n d → d < n → {W : Type} (y : H n W) → componentH n d y ≡ 0ₕ d
  vanish n d (k , q) = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → isConnectedPoint.elim n
      {B = λ y → component n d y ≡ 0ₖ d} (isConnectedEM n)
      (λ y → subst (λ j → isOfHLevel j (component n d y ≡ 0ₖ d)) q
        (isOfHLevelPlus k (isOfHLevelPath' (suc d) (hLevelEM ℤ/2 d) _ _)))
      (0ₖ n , component-zero n d) (f w))

  above : ∀ n d → ¬ (d ≤ n +' n) → {W : Type} (x : H n W) → componentH n d x ≡ 0ₕ d
  above n d e = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → high-digit (n +' n) d e (λ t → norm t n (λ _ → f w)))

component∙ : ∀ n d → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 d
component∙ n d = component n d , component-zero n d

-- Only the degree m coefficient survives in the Horner prefix through degree m.
module Horner (W : Type) (m : ℕ) where
  P : H m W → ∀ n → H n (RP × W)
  P x zero = pullH 0 snd (componentH m 0 x)
  P x (suc n) = join n (P x n) (componentH m (suc n) x)

  opaque
    expansion : ∀ x → T m x ≡ P x (m +' m)
    expansion x = go _ (T m x) (λ d _ → component-T m d x)
      where
      go : ∀ n v → (∀ d → d ≤ n → coefficient n d v ≡ componentH m d x) → v ≡ P x n
      go zero v h = ground v ∙ cong (pullH 0 snd) (sym (last 0 v) ∙ h 0 ≤-refl)
      go (suc n) v h = split-step n v ∙ cong₂ (join n)
        (go n (prefix n v) (λ d p → sym (peel n d p v) ∙ h d (≤-suc p)))
        (sym (last _ v) ∙ h _ ≤-refl)

    start : ∀ x n → n ≤ m → P x n ≡ pullH n snd (componentH m n x)
    start x zero p = refl
    start x (suc n) p = cong (_+ₕ pullH (suc n) snd (componentH m (suc n) x))
      (cong (raise n u) (start x n (≤-trans (≤-suc ≤-refl) p)
        ∙ cong (pullH n snd) (vanish m n p x)) ∙ raise-zero n u)
      ∙ lUnitₕ _ _

opaque
  line-as : {W : Type} (a b : H 1 W) (c : H 2 W)
    → componentH 1 1 a ≡ b → cupH 1 1 a a ≡ c
    → T 1 a ≡ raise 1 u (pullH 1 snd b) +ₕ pullH 2 snd c
  line-as {W} a b c p q = Horner.expansion W 1 a ∙ cong₂ (join 1)
    (Horner.start W 1 a 1 ≤-refl ∙ cong (pullH 1 snd) p) (SqH-top 1 a ∙ q)

-- On the diagonal, a mark trivializes the universal class x.
-- Thus x·Sq⁰(x) + x² = 0, and multiplication by x is injective.
private
  x : H 1 RP
  x = ∣ (λ a → a) ∣₂
  y : H 1 RP
  y = componentH 1 1 x
  xy xx : H 2 RP
  xy = cupH 1 1 x y
  xx = cupH 1 1 x x

  opaque
    diagonal : xy +ₕ xx ≡ 0ₕ 2
    diagonal = sym (cong (pullH 2 (λ a → a , a)) (line-as x y xx refl refl))
      ∙ cong ∣_∣₂ (funExt λ a → cong (norm a 1) (funExt λ i → sym (mark a i)) ∙ origin a 1)

    universal : y ≡ x
    universal = cong (pullH 1 (λ a → a , tt)) (cancel {W = Unit} 1
      (pullH 1 fst y) (pullH 1 fst x)
      (sym (pull-cup 1 1 fst x y) ∙ cong (pullH 2 fst) equal ∙ pull-cup 1 1 fst x x))
      where
      equal : xy ≡ xx
      equal = sym (rUnitₕ 2 xy) ∙ cong (xy +ₕ_) (sym (doubleH 2 xx))
        ∙ assocₕ 2 xy xx xx ∙ cong (_+ₕ xx) diagonal ∙ lUnitₕ 2 xx

opaque
  SqH-zero-deg1 : ∀ {ℓ} {Z : Type ℓ} (a : H 1 Z) → componentH 1 1 a ≡ a
  SqH-zero-deg1 = ST.elim (λ _ → isSetPathImplicit) (λ f → cong (pullH 1 f) universal)
