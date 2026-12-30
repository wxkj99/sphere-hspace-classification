{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Squares where

-- The degree d component is Sq^(d−m) on Hᵐ, extended by zero outside m ≤ d ≤ 2m.
open import Cohomology
open import Cohomology public using (zeroH; plus)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.HITs.Truncation as Tr
open import LW.CohBase public using (componentH; component-natural)
open import LW.CohBase using (Sq-top)
open import LW.Steenrod.Grading using (⌣ₖ₂)
open import LW.Coefficients public using (component∙)
open import LW.Coefficients using (above; SqH-zero-deg1)
open import LW.StableAlgebra public using (pull-add)
import LW.Stability as LW
open import Sphere.Suspension using (σ; susp)
open import Hopf.ModTwo public using (zero-plus)

private variable X : Type

sqClass : ∀ m r → H m X → H (m + r) X
sqClass m r = componentH m (m + r)

opaque
  entry-zero : ∀ {X} m d → componentH m d (zeroH {X} m) ≡ zeroH d
  entry-zero m d t = ST.∣ (λ _ → component∙ m d .snd t) ∣₂

  entry-add : ∀ m d (x y : H m X)
    → componentH m d (plus m x y) ≡ plus d (componentH m d x) (componentH m d y)
  entry-add m d x y with ≤Dec d (m +' m)
  ... | yes p = LW.additive m d p x y
  ... | no e = above m d e _ ∙ sym (cong₂ (plus d) (above m d e x) (above m d e y) ∙ zero-plus d)

  suspend-square : ∀ n r → r ≤ n → (x : H n X) →
    sqClass (suc n) r (σ n x) ≡ σ (n + r) (sqClass n r x)
  suspend-square n r p = LW.stable n (n + r)
    (subst (n + r ≤_) (sym (+'≡+ n n)) (≤-+-≤ ≤-refl p))

private
  Q : ∀ n → H n X → H n X
  Q n = componentH n n

  -- Test the universal class on the suspension before truncation, then use stability.
  step : ∀ k → (∀ {X : Type} (a : H (suc k) X) → Q (suc k) a ≡ a)
    → ∀ {X : Type} (u : H (2 + k) X) → Q (2 + k) u ≡ u
  step k ih = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong (pull n f) universal
    where
    d = suc k
    n = suc d
    Z = EM-raw∙ ℤ/2 d
    R : Iso (H n (K n)) (H n (Susp (typ Z)))
    R = ST.setTruncIso (Tr.univTrunc (2 + n) {B = K n , hLevelEM ℤ/2 n})
    a = Iso.inv (susp k (pt Z)) (Iso.fun R (ι n))
    e = Iso.sec (susp k (pt Z)) (Iso.fun R (ι n))
    universal : Q n (ι n) ≡ ι n
    universal = isoFunInjective R _ _
      (cong (Q n) (sym e) ∙ LW.stable d d (subst (d ≤_) (sym (+'≡+ d d)) ≤SumRight) a
       ∙ cong (σ d) (ih a) ∙ e)

opaque
  native-unit : ∀ m {X : Type} (a : H m X) → Q m a ≡ a
  native-unit zero = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ z →
    Sq-top 0 (f z) ∙ ℤ/2-elim {A = λ t → ⌣ₖ₂ {n = 0} {m = 0} t t ≡ t} refl refl (f z))
  native-unit 1 a = SqH-zero-deg1 a
  native-unit (suc (suc k)) = step k (native-unit (suc k))
