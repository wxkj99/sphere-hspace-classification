{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module HSpaceHopfAlgebra where

-- Cup squares and generator changes in the integer-cohomology model used by
-- the original Hopf invariant, uniformly in the sphere dimension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Int using (ℤ; pos; abs)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen; GroupEquivℤ-pres1)
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Sum as Sum
import Cubical.ZCohomology.Base as ZC
import Cubical.ZCohomology.GroupStructure as ZA
import Cubical.ZCohomology.RingStructure.CupProduct as ZCup
import Cubical.ZCohomology.RingStructure.RingLaws as ZL
import Cubical.Homotopy.HopfInvariant.Base as HI
open import Sphere.SuspCup using (pairing-square; turn; turn²)
open import Hopf.Invariant using (AttachingMap; H; H-library)

open PlusBis

opaque
  old-vanish : ∀ {ℓ} {F : Type ℓ} (n m : ℕ)
    (a : Susp F → ZC.coHomK n) (d : Susp F → ZC.coHomK m)
    → a north ≡ ZC.coHom-pt n → d south ≡ ZC.coHom-pt m
    → (x : Susp F) → ZCup._⌣ₖ_ {n = n} {m = m} (a x) (d x) ≡ ZC.coHom-pt (n +' m)
  old-vanish {F = F} n m a d aN dS = h
    where
    cup : ZC.coHomK n → ZC.coHomK m → ZC.coHomK (n +' m)
    cup = ZCup._⌣ₖ_ {n = n} {m = m}
    L : (y : ZC.coHomK m) → cup (a north) y ≡ ZC.coHom-pt (n +' m)
    L y = cong (λ x → cup x y) aN ∙ ZL.0ₖ-⌣ₖ n m y
    Q : (x : ZC.coHomK n) → cup x (d south) ≡ ZC.coHom-pt (n +' m)
    Q x = cong (cup x) dS ∙ ZL.⌣ₖ-0ₖ n m x
    h : (x : Susp F) → cup (a x) (d x) ≡ ZC.coHom-pt (n +' m)
    h north = L (d north)
    h south = Q (a south) ∙ sym (Q (a north)) ∙ L (d south)
    h (merid f i) j = pairing-square cup (cong a (merid f))
      (cong d (merid f)) (ZC.coHom-pt (n +' m)) L Q i j

opaque
  old-square : ∀ {ℓ} {F : Type ℓ} (n : ℕ) (c : Susp F → ZC.coHomK n)
    → c north ≡ ZC.coHom-pt n
    → (x : Susp F) → ZCup._⌣ₖ_ {n = n} {m = n} (c x) (c x)
      ≡ ZCup._⌣ₖ_ {n = n} {m = n} (c south) (c x)
  old-square {F = F} n c cN x =
    cong (λ y → ZCup._⌣ₖ_ {n = n} {m = n} y (c x))
      (sym (ZA.-+cancelₖ n (c x) (c south)))
    ∙ ZL.rightDistr-⌣ₖ n n (ZA._-ₖ_ {n = n} (c x) (c south)) (c south) (c x)
    ∙ cong (λ y → ZA._+ₖ_ {n = n +' n} y (cup (c south) (c x))) vanishes
    ∙ ZA.lUnitₖ (n +' n) (cup (c south) (c x))
    where
    cup : ZC.coHomK n → ZC.coHomK n → ZC.coHomK (n +' n)
    cup = ZCup._⌣ₖ_ {n = n} {m = n}
    vanishes : cup (ZA._-ₖ_ {n = n} (c x) (c south)) (c x) ≡ ZC.coHom-pt (n +' n)
    vanishes = cong (λ y → cup (ZA._-ₖ_ {n = n} (c y) (c south)) (c y))
        (sym (turn² x))
      ∙ old-vanish {F = F} n n (λ y → ZA._-ₖ_ {n = n} (c (turn y)) (c south))
          (λ y → c (turn y)) (ZA.rCancelₖ n (c south)) cN (turn x)

-- Pullback, with its underlying function exposed for cup naturality.
pull : ∀ {ℓ₁ ℓ₂} {X : Type ℓ₁} {Y : Type ℓ₂}
  (n : ℕ) → Iso X Y → GroupEquiv (ZA.coHomGr n Y) (ZA.coHomGr n X)
pull n f = GroupIso→GroupEquiv (ZA.coHomIso n f)

opaque
  pull-cup : ∀ {ℓ₁ ℓ₂} {X : Type ℓ₁} {Y : Type ℓ₂}
    (n m : ℕ) (f : Iso X Y) (x : ZC.coHom n Y) (y : ZC.coHom m Y)
    → pull (n +' m) f .fst .fst (ZCup._⌣_ {n = n} {m = m} x y)
      ≡ ZCup._⌣_ {n = n} {m = m} (pull n f .fst .fst x) (pull m f .fst .fst y)
  pull-cup n m f = ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
    (λ _ _ → refl)

-- Degree transport is a group equivalence whose underlying map is the
-- exact substitution appearing in the library's Hopf invariant.
degree-equiv : ∀ {ℓ} {X : Type ℓ} {n m : ℕ} (p : n ≡ m)
  → GroupEquiv (ZA.coHomGr n X) (ZA.coHomGr m X)
fst (degree-equiv {X = X} p) = substEquiv (λ n → ZC.coHom n X) p
snd (degree-equiv {X = X} {n = n} p) = makeIsGroupHom λ x y →
  J (λ m p → subst (λ n → ZC.coHom n X) p (ZA._+ₕ_ {n = n} x y)
      ≡ ZA._+ₕ_ {n = m} (subst (λ n → ZC.coHom n X) p x)
          (subst (λ n → ZC.coHom n X) p y))
    (transportRefl _ ∙ cong₂ (ZA._+ₕ_ {n = n})
      (sym (transportRefl x)) (sym (transportRefl y))) p

-- Supplying a generator whose square is again a generator proves unit Hopf
-- invariant, without fixing either generator's sign and in every dimension.
opaque
  original-unit-from-square : (k : ℕ) (f : AttachingMap k)
    (τ : ZC.coHom (2 + k) (HI.HopfInvariantPush k (fst f)))
    (γd : GroupEquiv ℤGroup
      (ZA.coHomGr (2 + k) (HI.HopfInvariantPush k (fst f))))
    (γtop : GroupEquiv ℤGroup
      (ZA.coHomGr ((2 + k) +' (2 + k)) (HI.HopfInvariantPush k (fst f))))
    → γd .fst .fst (pos 1) ≡ τ
    → γtop .fst .fst (pos 1) ≡ ZCup._⌣_ {n = 2 + k} {m = 2 + k} τ τ
    → abs (H k f) ≡ 1
  original-unit-from-square k f τ γd γtop d-one top-one =
    cong abs (H-library k f)
    ∙ cong (λ a → abs (target .fst .fst a))
        (square (groupEquivPresGen _ (GroupIso→GroupEquiv (HI.Hopfα-Iso k f)) α
          (Sum.inl (HI.Hopfα-Iso-α k f)) (invGroupEquiv γd)) ∙ sym top-one)
    ∙ GroupEquivℤ-pres1 (compGroupEquiv γtop target) _ refl
    where
    α : ZC.coHom (2 + k) (HI.HopfInvariantPush k (fst f))
    α = HI.Hopfα k f
    cup : ZC.coHom (2 + k) (HI.HopfInvariantPush k (fst f))
      → ZC.coHom (2 + k) (HI.HopfInvariantPush k (fst f))
      → ZC.coHom ((2 + k) +' (2 + k)) (HI.HopfInvariantPush k (fst f))
    cup = ZCup._⌣_ {n = 2 + k} {m = 2 + k}
    lift-generator : {z : ℤ} → invEq (fst γd) α ≡ z → α ≡ γd .fst .fst z
    lift-generator p = sym (secEq (fst γd) α) ∙ cong (γd .fst .fst) p
    square : (invEq (fst γd) α ≡ pos 1) Sum.⊎ (invEq (fst γd) α ≡ -1)
      → cup α α ≡ cup τ τ
    square (Sum.inl p) = cong₂ cup (lift-generator p ∙ d-one) (lift-generator p ∙ d-one)
    square (Sum.inr p) = cong₂ cup q q ∙ ZL.-ₕDistₗᵣ (2 + k) (2 + k) τ τ
      where
      q : α ≡ ZA.-ₕ_ {n = 2 + k} τ
      q = lift-generator p ∙ IsGroupHom.presinv (snd γd) (pos 1)
        ∙ cong (ZA.-ₕ_ {n = 2 + k}) d-one
    target : GroupEquiv
      (ZA.coHomGr ((2 + k) +' (2 + k)) (HI.HopfInvariantPush k (fst f))) ℤGroup
    target = compGroupEquiv
      (degree-equiv (λ i → suc (suc (suc (+-suc k k i)))))
      (GroupIso→GroupEquiv (HI.Hopfβ-Iso k f))
