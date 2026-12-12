{-# OPTIONS --safe --lossy-unification #-}

module Sphere.Steenrod.Properties where

open import Sphere.Steenrod.Compatibility
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Sphere.Steenrod.Base

open import Cubical.Cohomology.EilenbergMacLane.Base

open import Cubical.Foundations.Transport
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod

open import Cubical.Data.Empty as ⊥
open import Cubical.Data.Nat
open import Cubical.Data.Sigma

open import Cubical.HITs.SetTruncation as ST

open import Cubical.Data.Nat.Order

open Iso
open PlusBis

private
  cupℤ/2 : (n m : ℕ) → Kℤ/2 n → Kℤ/2 m → Kℤ/2 (n +' m)
  cupℤ/2 n m = _⌣ₖ_ {G'' = ℤ/2Ring} {n = n} {m = m}

open EM-subst ℤ/2

Sqₖ≡⌣ₖ : {n : ℕ} (x : Kℤ/2 n) → Sqₖ {n = n} n x ≡ cupℤ/2 n n x x
Sqₖ≡⌣ₖ {n = zero} = ℤ/2-elim refl refl
Sqₖ≡⌣ₖ {n = suc n} x =
     (λ i → Sqₖ∙-gen (suc n) (suc n)
              (isPropTrichotomy (suc n ≟ suc n)
              (eq refl) i) .fst x)
  ∙ transportRefl _

ΩSqFun : (n i : ℕ) → Ω (EM∙ ℤ/2 (suc n)) →∙ Ω (EM∙ ℤ/2 (i +' suc n))
fst (ΩSqFun n i) x =
  substΩEM (+'-suc' i n) .fst
   (EM→ΩEM+1 (i +' n) (Sqₖ {n = n} i (ΩEM+1→EM n x)))
snd (ΩSqFun n i) =
      cong (substΩEM (+'-suc' i n) .fst)
         (cong (EM→ΩEM+1 (i +' n))
           (cong (Sqₖ i)
             (ΩEM+1→EM-refl n)
          ∙ Sqₖ∙ i .snd)
        ∙ EM→ΩEM+1-0ₖ (i +' n))
  ∙ substΩEM (+'-suc' i n) .snd

-- Technical lemmas for the stability proof.
private
  wrap-id : (n : ℕ) {x : Kℤ/2 n} (r q1 q2 : x ≡ x)
    → q1 ≡ q2 → q1 ≡ sym r ∙∙ q2 ∙∙ r
  wrap-id zero {x = x} r _ _ _ = hLevelEM _ 0 _ _ _ _
  wrap-id (suc n) {x = x} r q1 =
    J> (lUnit q1
    ∙ cong (_∙ q1) (sym (lCancel r))
    ∙ sym (assoc _ _ _)
    ∙ (cong (sym r ∙_) (isCommΩEM-base n x r q1)))
    ∙ sym (doubleCompPath≡compPath _ _ _)

  module _ {i n : ℕ} where
    ℕP = (+'-comm (suc i) (suc (suc n)) ∙
          (λ i₂ → +'-suc (suc n) (suc i) (~ i₂)))
         ∙ (λ i₂ → suc (+'-comm (suc n) (suc i) i₂))

    helplem : (x : _)
      → substΩEM (sym ℕP) .fst
           (EM→ΩEM+1 (suc (suc (i + n))) x)
       ≡ EM→ΩEM+1 (suc (i + suc n))
           (substEM (cong suc (sym (+-suc i n))) .fst x)
    helplem x =
        substℕSwap {B = λ n → Ω (Kℤ/2∙ n) .fst}
                    (sym ℕP) (sym (cong (2 +_) (+-suc i n)))
                    (EM→ΩEM+1 (suc (suc (i + n))) x)
      ∙ substCommSlice Kℤ/2 (λ n → fst (Ω (Kℤ/2∙ (suc n))))
          EM→ΩEM+1 (cong suc (sym (+-suc i n))) x

cong₂-cupℤ/2 : (n : ℕ) (q : 0ₖ n ≡ 0ₖ n) → cong₂ (cupℤ/2 n n) q q ≡ refl
cong₂-cupℤ/2 = cong₂-⌣ₖ ℤ/2Ring

opaque
  preΩSqₖ∙ : (n i : ℕ) → Trichotomy i n
    → ΩSqFun n i ≡ Ω→ (Sqₖ∙ {n = suc n} i)
  preΩSqₖ∙ zero zero p =
    →∙Homogeneous≡ (isHomogeneousPath _ _)
       (funExt λ x → cong (subst (λ n → fst (Ω (EM∙ ℤ/2 n))) (+'-suc' zero zero))
         (Iso.sec (Iso-EM-ΩEM+1 zero) x)
       ∙ transportRefl x
       ∙ wrap-id 1 refl x _ refl)
  preΩSqₖ∙ zero (suc i) (lt x) = ⊥.rec (snotz (sym (+-suc _ _) ∙ x .snd))
  preΩSqₖ∙ zero (suc i) (eq p) = ⊥.rec (snotz p)
  preΩSqₖ∙ zero (suc i) (gt (zero , p)) =
      →∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt main
         ∙ sym (cong fst Ω→-triv))
    ∙ cong (Ω→ ∘ Sqₖ∙-gen 1 (suc i))
           (isPropTrichotomy (eq (sym p)) (suc i ≟ 1))
    where
    cong₂-lem : (q : snd (Kℤ/2∙ 1) ≡ snd (Kℤ/2∙ 1))
       → cong (substEM (cong (_+' 1) p) .fst)
               (cong₂ (cupℤ/2 1 1) q q)
        ≡ refl
    cong₂-lem q = cong (cong (substEM (cong (_+' 1) p) .fst)) (cong₂-cupℤ/2 1 q)

    Ω→-triv : Ω→ (Sqₖ∙-gen 1 (suc i) (eq (sym p))) ≡ ((λ _ → refl) , refl)
    Ω→-triv = →∙Homogeneous≡ (isHomogeneousPath _ _)
         (funExt λ q → cong₂ (λ x y → sym x ∙∙ y ∙∙ x) refl (cong₂-lem q)
                      ∙ ∙∙lCancel _)

    main : (x : _) → ΩSqFun zero (suc i) .fst x ≡ refl
    main x = cong (subst (λ x₁ → fst (Ω (EM∙ ℤ/2 x₁))) (+'-suc' (suc i) zero))
                  (cong (EM→ΩEM+1 (suc i))
                    (λ j → Sqₖ∙-gen 0 (suc i)
                           (isPropTrichotomy (suc i ≟ 0)
                           (gt (i , +-comm i 1)) j) .fst (ΩEM+1→EM zero x))
                 ∙ EM→ΩEM+1-0ₖ (suc i))
           ∙ substΩEM (+'-suc' (suc i) zero) .snd
  preΩSqₖ∙ zero (suc i) (gt (suc x , p)) =
    →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt (λ q
        → cong (subst (λ n → fst (Ω (EM∙ ℤ/2 n))) (+'-suc' (suc i) zero))
                (cong (EM→ΩEM+1 (suc i))
                  ((λ j → Sqₖ∙-gen zero (suc i) (isPropTrichotomy (suc i ≟ zero)
                    (gt (i , +-comm i 1)) j) .fst (ΩEM+1→EM zero q))))
         ∙ cong (substΩEM (+'-suc' (suc i) zero) .fst) (EM→ΩEM+1-0ₖ _)
         ∙ substΩEM (+'-suc' (suc i) zero) .snd))
    ∙ sym (Ω^→const 1)
    ∙ cong (Ω→ ∘ Sqₖ∙-gen 1 (suc i))
           (isPropTrichotomy (gt (x , +-suc x 1 ∙ p)) (suc i ≟ 1))
  preΩSqₖ∙ (suc n) zero p =
      →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ q →
           substℕSwap {B = fst ∘ Ω ∘ Kℤ/2∙} (+'-suc' zero (suc n)) refl _
         ∙ transportRefl _
         ∙ cong (EM→ΩEM+1 (suc n))
              ((λ j → Sqₖ∙-gen (suc n) zero
                (isPropTrichotomy (lt (n , +-comm n 1)) (zero ≟ suc n) j)
                 .fst (ΩEM+1→EM (suc n) q)))
         ∙ Iso.sec (Iso-EM-ΩEM+1 (suc n)) q))
    ∙ sym Ω→id
    ∙ cong (Ω→ ∘ Sqₖ∙-gen (suc (suc n)) zero)
        (isPropTrichotomy
          (lt (suc n , +-comm (suc n) 1))
          (zero ≟ (suc (suc n))))
  preΩSqₖ∙ (suc n) (suc i) (lt (zero , p)) =
       →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ q →
          substℕSwap {B = λ n → Ω (Kℤ/2∙ n) .fst}
            (+'-suc' (suc i) (suc n)) (sym (cong (2 +_) (+-suc i n)))
            (EM→ΩEM+1 (suc (suc (i + n))) (Sqₖ (suc i) (ΩEM+1→EM (suc n) q)))
              ∙ substCommSlice Kℤ/2 (λ n → fst (Ω (Kℤ/2∙ (suc n))))
                               EM→ΩEM+1 (cong suc (sym (+-suc i n)))
                               (Sqₖ (suc i) (ΩEM+1→EM (suc n) q))
             ∙ cong (EM→ΩEM+1 (suc (i + suc n)))
                 (cong (subst Kℤ/2 (cong suc (sym (+-suc i n))))
                   λ k → Sqₖ∙-gen (suc n) (suc i)
                             (isPropTrichotomy (suc i ≟ suc n)
                              (lt (0 , p)) k) .fst (ΩEM+1→EM (suc n) q))))
    ∙ (sym (secEq (deloopKℤ/2FunIso (suc n) (suc i) (0 , p)) _)
    ∙ cong Ω→ (sym help))
    ∙ cong Ω→ λ j → Sqₖ∙-gen (suc (suc n)) (suc i)
              (isPropTrichotomy (lt (1 , cong suc p)) (suc i ≟ suc (suc n)) j)
    where
    help : Sqₖ∙-gen (suc (suc n)) (suc i) (lt (1 , cong suc p))
         ≡ invEq (deloopKℤ/2FunIso (suc n) (suc i) (0 , p))
                 ((EM→ΩEM+1∙ ((suc (i + suc n))))
                 ∘∙ ((substEM (cong suc (sym (+-suc i n)))
                  ∘∙ Sqₖ∙-gen (suc n) (suc i) (lt (0 , p)))
                  ∘∙ (ΩEM+1→EM∙ (suc n))))
    help = cong (invEq (deloopKℤ/2FunIso (suc n) (suc i) (0 , p)))
           (→∙Homogeneous≡ (isHomogeneousPath _ _)
             (funExt (λ q →
                helplem (substEM (cong (_+' suc n) (cong predℕ (sym p))) .fst
                (fib-deloop n .fst .fst (ΩEM+1→EM (suc n) q))))))
  preΩSqₖ∙ (suc n) (suc i) (lt (suc x , p)) =
     →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ q →
            substℕSwap {B = λ n → Ω (Kℤ/2∙ n) .fst}
               (+'-suc' (suc i) (suc n))
               (sym (cong (suc ∘ suc) (+-suc i n)))
               (EM→ΩEM+1 (suc (suc (i + n)))
               (Sqₖ (suc i) (ΩEM+1→EM (suc n) q)))
         ∙∙ substCommSlice Kℤ/2 (λ n → fst (Ω (Kℤ/2∙ (suc n))))
               EM→ΩEM+1 (cong suc (sym (+-suc i n)))
                (Sqₖ (suc i) (ΩEM+1→EM (suc n) q))
         ∙∙ cong (EM→ΩEM+1 (suc (i + suc n)))
             (cong (fst (substEM (cong suc (sym (+-suc i n)))))
               λ k → Sqₖ∙-gen (suc n) (suc i)
                 (isPropTrichotomy (suc i ≟ suc n) (lt (suc x , p)) k)
                 .fst (ΩEM+1→EM (suc n) q))))
    ∙ sym (secEq (deloopKℤ/2FunIso (suc n) (suc i) (suc x , p)) guy)
    ∙ cong Ω→ (sym help)
    ∙ cong Ω→ λ j → Sqₖ∙-gen (suc (suc n)) (suc i)
              (isPropTrichotomy (lt (suc (suc x) ,  cong suc p))
              (suc i ≟ suc (suc n)) j)
    where
    guy : Ω (Kℤ/2∙ (suc (suc n))) →∙ Ω (Kℤ/2∙ (suc i +' suc (suc n)))
    guy = (EM→ΩEM+1 ((suc (i + suc n))) , EM→ΩEM+1-0ₖ (suc (i + suc n)))
                 ∘∙ ((substEM (cong suc (sym (+-suc i n)))
                  ∘∙ Sqₖ∙-gen (suc n) (suc i) (lt (((suc x)) , p)))
                  ∘∙ (ΩEM+1→EM∙ (suc n)))

    help : Sqₖ∙-gen (suc (suc n)) (suc i) (lt (2 + x , cong suc p))
        ≡ invEq (deloopKℤ/2FunIso (suc n) (suc i) (suc x , p)) guy
    help = cong (invEq (deloopKℤ/2FunIso (suc n) (suc i) (suc x , p)))
                (→∙Homogeneous≡ (isHomogeneousPath _ _)
                  (funExt λ q
                   → cong (substΩEM (sym ℕP) .fst)
                           (λ _ → EM→ΩEM+1 (suc (suc (i + n)))
                             (Sqₖ∙-gen (suc n) (suc i)
                                (lt (suc x , p)) .fst (ΩEM+1→EM (suc n) q)))
                    ∙ helplem (Sqₖ∙-gen (suc n) (suc i)
                         (lt (suc x , p)) .fst (ΩEM+1→EM (suc n) q))))

  preΩSqₖ∙ (suc n) (suc i) (eq p) =
      →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ q →
          cong (substΩEM (+'-suc' (suc i) (suc n)) .fst)
               (cong (EM→ΩEM+1 (suc (suc (i + n))))
                 (λ j → Sqₖ∙-gen (suc n) (suc i)
                          (isPropTrichotomy
                          (suc i ≟ suc n) (eq p) j) .fst
                          (ΩEM+1→EM (suc n) q))
             ∙ sym (substCommSlice Kℤ/2 (fst ∘ Ω ∘ Kℤ/2∙ ∘ suc) EM→ΩEM+1
                 (cong (_+' suc n) (sym p))
                 (cupℤ/2 (suc n) (suc n)
                   (ΩEM+1→EM (suc n) q) (ΩEM+1→EM (suc n) q))))
         ∙ sym (substComposite (fst ∘ Ω ∘ Kℤ/2∙)
            (λ i₁ → suc (p (~ i₁) +' suc n)) (+'-suc' (suc i) (suc n)) _)
         ∙ substℕSwap _ _ _
         ∙ substComposite (fst ∘ Ω ∘ Kℤ/2∙)
            (+'-suc' (suc n) (suc n)) (λ i₁ → sym p i₁ +' suc (suc n)) _
         ∙ sym (Ω→H≡ (⌣-deloop (suc n) .fst q))))
    ∙ (λ i → Ω→ H ∘∙ (fib-deloop (suc n) .snd (~ i)))
    ∙ sym (Ω→∘∙ H (fib-deloop (suc n) .fst))
    ∙ cong Ω→ (sym help)
    ∙ cong Ω→ λ j → Sqₖ∙-gen (suc (suc n)) (suc i)
       (isPropTrichotomy (lt (zero , cong suc p)) (suc i ≟ suc (suc n)) j)
    where
    H : Kℤ/2∙ (suc (suc (n + suc n))) →∙ Kℤ/2∙ (suc (suc (i + suc n)))
    H = substEM (cong (_+' suc (suc n)) (sym p))

    Ω→H≡  : (x : _)
      → Ω→ H .fst x
       ≡ substΩEM (λ i → ((sym p i) +' suc (suc n))) .fst x
    Ω→H≡ x i = substΩEM≡ (λ i → ((sym p i) +' suc (suc n))) (~ i) .fst x

    help : Sqₖ∙-gen (suc (suc n)) (suc i) (lt (0 , cong suc p))
         ≡ H ∘∙ fib-deloop (suc n) .fst
    help = →∙Homogeneous≡ (isHomogeneousEM (suc (suc (i + suc n)))) refl

  preΩSqₖ∙ (suc n) (suc i) (gt (zero , p)) =
      →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ q →
          cong (substΩEM (+'-suc' (suc i) (suc n)) .fst)
                   (cong (EM→ΩEM+1 (suc (suc (i + n))))
                     (λ j → Sqₖ∙-gen (suc n) (suc i)
                             (isPropTrichotomy (suc i ≟ suc n)
                               (gt (0 , p)) j) .fst (ΩEM+1→EM (suc n) q))
                  ∙ EM→ΩEM+1-0ₖ (suc (suc (i + n))))
    ∙∙ (substΩEM (+'-suc' (suc i) (suc n)) .snd
                 ∙ sym (∙∙lCancel _))
    ∙∙ cong₂ (λ x y → sym x ∙∙ y ∙∙ x) refl
         (sym (cong (cong (subst (λ m → Kℤ/2 m) (cong (_+' suc (suc n)) p)))
           (cong₂-cupℤ/2 (suc (suc n)) q)))))
    ∙ cong (Ω→ ∘ Sqₖ∙-gen (suc (suc n)) (suc i))
        (isPropTrichotomy
          (eq (sym p))
          (suc i ≟ suc (suc n)))
  preΩSqₖ∙ (suc n) (suc i) (gt (suc x , p)) =
    →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt (λ q →
        cong (substΩEM (+'-suc' (suc i) (suc n)) .fst)
         (cong (EM→ΩEM+1 (suc (suc (i + n))))
           (λ j → Sqₖ∙-gen (suc n) (suc i)
              (isPropTrichotomy (suc i ≟ suc n) (gt (suc x , p)) j) .fst
                (ΩEM+1→EM (suc n) q))
         ∙ EM→ΩEM+1-0ₖ (suc (suc (i + n))))
      ∙ substΩEM (+'-suc' (suc i) (suc n)) .snd))
    ∙ sym Ω→const
    ∙ cong Ω→ (cong (Sqₖ∙-gen (suc (suc n)) (suc i))
       (isPropTrichotomy (gt (x , +-suc x (2 + n) ∙ p)) (suc i ≟ suc (suc n))))

  ΩSqₖ∙ : (n i : ℕ) → ΩSqFun n i ≡ Ω→ (Sqₖ∙ {n = suc n} i)
  ΩSqₖ∙ n i = preΩSqₖ∙ n i (i ≟ n)

  ΩSqₖ : (n i : ℕ) → substΩEM (+'-suc' i n) .fst
                     ∘ EM→ΩEM+1 (i +' n)
                     ∘ Sqₖ {n = n} i
                     ∘ ΩEM+1→EM n
                     ≡ Ω→ (Sqₖ∙ {n = suc n} i) .fst
  ΩSqₖ n i = cong fst (ΩSqₖ∙ n i)

-- Stability in EM coordinates.  In fact there is no restriction on i or n.
-- The transport identifies suc (i +' n) with i +' suc n.
opaque
  S-stab : (n i : ℕ)
    → Ω→ (Sqₖ∙ {n = suc n} i) ∘∙ EM→ΩEM+1∙ n
     ≡ substΩEM (+'-suc' i n)
         ∘∙ (EM→ΩEM+1∙ (i +' n) ∘∙ Sqₖ∙ {n = n} i)
  S-stab n i = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ x → sym (funExt⁻ (ΩSqₖ n i) (EM→ΩEM+1 n x))
      ∙ cong (substΩEM (+'-suc' i n) .fst
                ∘ EM→ΩEM+1 (i +' n) ∘ Sqₖ {n = n} i)
          (Iso.ret (Iso-EM-ΩEM+1 n) x))

open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod
  using (coHomRedℤ)
open import Cubical.HITs.Susp
open import Cubical.Data.Int using (pos)

-- This is the inverse of the library's reduced-cohomology suspension iso,
-- not an independently chosen equivalence.
σIso : ∀ {ℓ} (n : ℕ) (X : Pointed ℓ)
  → Iso (coHomRed n ℤ/2 X)
         (coHomRed (suc n) ℤ/2 (Susp∙ (typ X)))
σIso n X = invIso (fst (coHomRedℤ.suspMapIso {G = ℤ/2} (pos n) {A = X}))

σ : ∀ {ℓ} (n : ℕ) (X : Pointed ℓ)
  → coHomRed n ℤ/2 X → coHomRed (suc n) ℤ/2 (Susp∙ (typ X))
σ n X = Iso.fun (σIso n X)

private
  -- A postcomposition square for the Susp–Ω adjunction.  The meridian
  -- square is exactly the filler for basepoint conjugation in Ω→.
  opaque
    susp-postcomp : ∀ {ℓ ℓ' ℓ''} {X : Pointed ℓ}
      {B : Pointed ℓ'} {C : Pointed ℓ''}
      → isHomogeneous C → (h : B →∙ C) (f : X →∙ Ω B)
      → h ∘∙ toΩ→fromSusp f ≡ toΩ→fromSusp (Ω→ h ∘∙ f)
    susp-postcomp {X = X} {B = B} {C = C} hom h f =
      →∙Homogeneous≡ hom (funExt main)
      where
      main : (x : Susp (typ X))
        → fst h (fst (toΩ→fromSusp f) x)
         ≡ fst (toΩ→fromSusp (Ω→ h ∘∙ f)) x
      main north = snd h
      main south = snd h
      main (merid a j) k =
        doubleCompPath-filler (sym (snd h))
          (cong (fst h) (fst f a)) (snd h) k j

  σ-map : ∀ {ℓ} {X : Pointed ℓ} (n : ℕ)
    → X →∙ Kℤ/2∙ n → Susp∙ (typ X) →∙ Kℤ/2∙ (suc n)
  σ-map n = coHomRedℤ.toSusp-coHomRed {G = ℤ/2} n

  opaque
    σ-map-adj : ∀ {ℓ} {X : Pointed ℓ} (n : ℕ)
      (f : X →∙ Kℤ/2∙ n)
      → σ-map n f ≡ toΩ→fromSusp (EM→ΩEM+1∙ n ∘∙ f)
    σ-map-adj n f = →∙Homogeneous≡ (isHomogeneousEM (suc n))
      (funExt λ { north → refl ; south → refl ; (merid a j) → refl })

    Sq-σ-map : ∀ {ℓ} {X : Pointed ℓ} (n i : ℕ)
      (f : X →∙ Kℤ/2∙ n)
      → Sqₖ∙ {n = suc n} i ∘∙ σ-map n f
       ≡ substEM (+'-suc' i n)
           ∘∙ σ-map (i +' n) (Sqₖ∙ {n = n} i ∘∙ f)
    Sq-σ-map {X = X} n i f =
        cong (Sqₖ∙ {n = suc n} i ∘∙_) (σ-map-adj n f)
      ∙ susp-postcomp (isHomogeneousEM (i +' suc n))
          (Sqₖ∙ {n = suc n} i) (EM→ΩEM+1∙ n ∘∙ f)
      ∙ cong toΩ→fromSusp loop-square
      ∙ sym (susp-postcomp (isHomogeneousEM (i +' suc n))
          (substEM (+'-suc' i n))
          (EM→ΩEM+1∙ (i +' n) ∘∙ (Sqₖ∙ {n = n} i ∘∙ f)))
      ∙ cong (substEM (+'-suc' i n) ∘∙_)
          (sym (σ-map-adj (i +' n) (Sqₖ∙ {n = n} i ∘∙ f)))
      where
      loop-square : Ω→ (Sqₖ∙ {n = suc n} i) ∘∙ (EM→ΩEM+1∙ n ∘∙ f)
        ≡ Ω→ (substEM (+'-suc' i n))
            ∘∙ (EM→ΩEM+1∙ (i +' n) ∘∙ (Sqₖ∙ {n = n} i ∘∙ f))
      loop-square = →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ x → funExt⁻ (cong fst (S-stab n i)) (fst f x)
          ∙ cong (λ g → fst g (EM→ΩEM+1 (i +' n)
                         (Sqₖ {n = n} i (fst f x))))
              (substΩEM≡ (+'-suc' i n)))

    coHomRed-subst : ∀ {ℓ} (X : Pointed ℓ) {n m : ℕ} (p : n ≡ m)
      (x : coHomRed n ℤ/2 X)
      → ST.map (substEM p ∘∙_) x
       ≡ subst (λ k → coHomRed k ℤ/2 X) p x
    coHomRed-subst X {n = n} =
      J (λ m p → (x : coHomRed n ℤ/2 X)
          → ST.map (substEM p ∘∙_) x
           ≡ subst (λ k → coHomRed k ℤ/2 X) p x)
        (λ x → base x ∙ sym (transportRefl x))
      where
      base : (x : coHomRed n ℤ/2 X)
        → ST.map (substEM refl ∘∙_) x ≡ x
      base = ST.elim (λ _ → isSetPathImplicit)
        (λ f → cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n)
          (funExt λ a → transportRefl (fst f a))))

-- Suspension stability on reduced cohomology, including degree zero.
-- For positive degrees coHomRed is equivalent to coHom via coHom≅coHomRed.
opaque
  Sq-σ : ∀ {ℓ} (n i : ℕ) (X : Pointed ℓ) (x : coHomRed n ℤ/2 X)
    → SqRed i (σ n X x)
     ≡ subst (λ k → coHomRed k ℤ/2 (Susp∙ (typ X))) (+'-suc' i n)
         (σ (i +' n) X (SqRed i x))
  Sq-σ n i X = ST.elim (λ _ → isSetPathImplicit)
    λ f → cong ∣_∣₂ (Sq-σ-map n i f)
      ∙ coHomRed-subst (Susp∙ (typ X)) (+'-suc' i n)
          ∣ σ-map (i +' n) (Sqₖ∙ {n = n} i ∘∙ f) ∣₂

open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)

-- The corresponding identities for the draft's unreduced operation Sq.
opaque
  Sq≡⌣ : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (x : coHom n ℤ/2 X)
    → Sq n x ≡ _⌣_ {G'' = ℤ/2Ring} {n = n} {m = n} x x
  Sq≡⌣ n = ST.elim (λ _ → isSetPathImplicit)
    λ f → cong ∣_∣₂ (funExt λ x → Sqₖ≡⌣ₖ {n = n} (f x))
