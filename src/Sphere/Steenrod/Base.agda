{-# OPTIONS --safe --lossy-unification #-}

module Sphere.Steenrod.Base where

open import Sphere.Steenrod.Compatibility
open import Cubical.Homotopy.Loopspace
open import Sphere.Steenrod.FibreDelooping
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.Order2

open import Cubical.Cohomology.EilenbergMacLane.Base

open import Cubical.Foundations.Transport
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism

open import Cubical.Algebra.Ring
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

isProp-fiberΩ→ : (n : ℕ)
     (g : (Ω (Kℤ/2∙ (suc n)) →∙ Ω (Kℤ/2∙ (n +' (suc n)))))
  → (isProp (fiber Ω→ g))
   × ((x : _) → isProp (Σ[ y ∈ _ ] (pre-alt-fibΩ x y g)))
isProp-fiberΩ→ n g = isOfHLevel-fiberΩ→ n 1 g (isConnectedEM (suc n))
         (subst (λ m → isOfHLevel m (Kℤ/2 (n +' suc n)))
           ℕlem
           (hLevelEM (Ring→AbGroup ℤ/2Ring) (n +' suc n)))
       , isOfHLevel-Total-pre-alt-fibΩ n 1 g (isConnectedEM (suc n))
         (subst (λ m → isOfHLevel m (Kℤ/2 (n +' suc n)))
           ℕlem
           (hLevelEM (Ring→AbGroup ℤ/2Ring) (n +' suc n)))
  where
  ℕlem : (2 + (n +' suc n)) ≡ suc (suc (n + n + 1))
  ℕlem = cong (suc ∘ suc) (+'≡+ n (suc n)
                        ∙ +-suc n n
                        ∙ +-comm 1 (n + n))

-- Ω K(n + 1,ℤ/2) ≃ K(n,ℤ/2) --ᶠ→ K(2n,ℤ/2) ≃ Ω K(2n + 1,ℤ/2)
-- where f := ⌣ₖ ∘ Δ
⌣-deloop : (n : ℕ)
  → (Ω (Kℤ/2∙ (suc n)) →∙ Ω (Kℤ/2∙ (n +' (suc n))))
fst (⌣-deloop n) x =
  subst (λ m → fst (Ω (Kℤ/2∙ m))) (+'-suc' n n)
       (EM→ΩEM+1 (n +' n) (cupℤ/2 n n (ΩEM+1→EM n x) (ΩEM+1→EM n x)))
snd (⌣-deloop n) =
  cong (subst (λ m → fst (Ω (Kℤ/2∙ m))) (+'-suc' n n))
       (cong (EM→ΩEM+1 (n +' n))
         (cong (λ x → cupℤ/2 n n x x) (ΩEM+1→EM-refl n) ∙ ⌣ₖ-0ₖ n n (0ₖ n))
         ∙ EM→ΩEM+1-0ₖ (n +' n))
     ∙ substΩEM-refl (+'-suc' n n)

fib-deloop : (n : ℕ) → fiber Ω→ (⌣-deloop n)
fib-deloop n = fib-deloop'
  where
  substResp· : {n : ℕ} (m : ℕ) (t : n ≡ m) (p q : _)
    → subst (λ m → fst (Ω (Kℤ/2∙ m))) t (p ∙ q)
     ≡ subst (λ m → fst (Ω (Kℤ/2∙ m))) t p
     ∙ subst (λ m → fst (Ω (Kℤ/2∙ m))) t q
  substResp· =
    J> λ p q → transportRefl _
              ∙ sym (cong₂ _∙_ (transportRefl p)
                               (transportRefl q))

  distrLem : (p q : EM ℤ/2 n)
    → cupℤ/2 n n p p +ₖ cupℤ/2 n n (p +ₖ q) (p +ₖ q)
     ≡ cupℤ/2 n n q q
  distrLem p q =
      cong (+ₖ-syntax (n +' n) (cupℤ/2 n n p p))
           cupℤ/2ΔDistr
     ∙ assocₖ (n +' n) _ _ _
     ∙ cong (_+ₖ cupℤ/2 n n q q) (+ₖ≡id-ℤ/2 (n +' n) _)
     ∙ lUnitₖ (n +' n) (cupℤ/2 n n q q)
    where
    cupℤ/2ΔDistr : cupℤ/2 n n (p +ₖ q) (p +ₖ q)
                 ≡ cupℤ/2 n n p p +ₖ cupℤ/2 n n q q
    cupℤ/2ΔDistr = distrR⌣ₖ n n p q (p +ₖ q)
         ∙ cong₂ _+ₖ_ (distrL⌣ₖ n n p p q) (distrL⌣ₖ n n q p q)
         ∙ sym (assocₖ (n +' n) _ _ _)
         ∙ cong (+ₖ-syntax (n +' n) (cupℤ/2 n n p p))
                (assocₖ (n +' n) _ _ _
               ∙ cong (λ z → z +ₖ cupℤ/2 n n q q)
                      (cong (+ₖ-syntax (n +' n) (p ⌣ₖ q))
                        (⌣ₖ-commℤ/2 n n q p
                      ∙ (λ i → subst (EM ℤ/2)
                           (isSetℕ _ _ (+'-comm n n) refl i)
                           (cupℤ/2 n n p q))
                      ∙ transportRefl (cupℤ/2 n n p q))
                    ∙ +ₖ≡id-ℤ/2 (n +' n) _)
               ∙ lUnitₖ (n +' n) (cupℤ/2 n n q q))
  abstract
    fib-deloop' : fiber Ω→ (⌣-deloop n)
    fib-deloop' = Iso.fun (Iso/alt-fibΩ/fibΩ→ (⌣-deloop n))
        (EM→Prop _ n (λ _ → isProp-fiberΩ→ n (⌣-deloop n) .snd _)
          (0ₖ (n +' suc n)
        , (⌣-deloop n .fst)
        , λ p → →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ q →
          sym (substResp· _ (+'-suc' n n) _ _)
        ∙ cong (subst (λ m → fst (Ω (Kℤ/2∙ m))) (+'-suc' n n))
               (cong₂ _∙_ (sym (EM→ΩEM+1-sym (n +' n) _)
                        ∙ cong (EM→ΩEM+1 (n +' n))
                           (-ₖConst-ℤ/2-gen (n +' n)
                             (cupℤ/2 n n (ΩEM+1→EM n p) (ΩEM+1→EM n p))))
                        (cong (EM→ΩEM+1 (n +' n))
                          (cong₂ (cupℤ/2 n n)
                            (ΩEM+1→EM-hom n p q)
                            (ΩEM+1→EM-hom n p q)))
              ∙ sym (EM→ΩEM+1-hom (n +' n) _ _)
              ∙ cong (EM→ΩEM+1 (n +' n))
                 (distrLem _ _)))))

-- equivalence K(n,ℤ/2) →∙ K(i + n,ℤ/2)
-- with ΩK(n,ℤ/2) →∙ ΩK(i + n,ℤ/2)
-- for i < n - 1 and n ≥ 1
deloopKℤ/2FunIso : (n i : ℕ) → (i < n)
  → Kℤ/2∙ (suc n) →∙ Kℤ/2∙ (i +' (suc n))
  ≃ Ω (Kℤ/2∙ (suc n)) →∙ Ω (Kℤ/2∙ (i +' (suc n)))
fst (deloopKℤ/2FunIso n i p) = Ω→
snd (deloopKℤ/2FunIso zero i p) =
  ⊥.rec (snotz (+-comm (suc i) (fst p) ∙ snd p))
snd (deloopKℤ/2FunIso (suc n) i (x , p)) = record { equiv-proof = isEq-deloop }
  where
  ℕPath : 2 + (i +' suc (x + suc i)) + x
         ≡ suc (suc (suc n + suc n + 0))
  ℕPath =
    (cong suc
        (cong suc
           (cong (_+ x) (+'≡+ i (suc (x + suc i)))
          ∙ (sym (+-assoc i (suc (x + suc i)) x)
          ∙ cong (λ z → i + suc z)
                 (sym (+-assoc x (suc i) x)
               ∙ cong (x +_) (cong suc (+-comm i x)
                            ∙ sym (+-suc x i)))
          ∙ +-suc i (x + (x + suc i))
          ∙ +-assoc (suc i) x (x + suc i)
          ∙ cong (_+ (x + suc i))
               (+-comm (suc i) x))
          ∙ sym (+'≡+ (x + suc i) (x + suc i)))
         ∙ (+'-suc (x + suc i) (x + suc i))
         ∙ +'-comm (suc (x + suc i)) (x + suc i))
     ∙ cong suc (cong₂ _+'_ p (cong suc p))
     ∙ cong (suc ∘ suc ∘ suc) (+-comm 0 (n + suc n)))

  abstract
    isEq-deloop :
      (g : Ω (Kℤ/2∙ (suc (suc n))) →∙ Ω (Kℤ/2∙ (i +' suc (suc n))))
      → isContr (fiber Ω→ g)
    isEq-deloop g =
      isOfHLevel-fiberΩ→ (suc n) 0 g (isConnectedEM (suc (suc n)))
       (subst2 (λ m n → isOfHLevel m (Kℤ/2 (i +' suc n)))
         ℕPath
         p
         (isOfHLevelPlus' {n = x} (2 + (i +' suc (x + suc i)))
           (hLevelEM (Ring→AbGroup ℤ/2Ring) (i +' suc (x + suc i)))))

ΩKℤ/2→Kℤ/2-FunSpaceIso : (n i : ℕ)
  → ((Ω (Kℤ/2∙ (suc n)) →∙ Ω (Kℤ/2∙ (i +' (suc n)))))
   ≃ (Kℤ/2∙ n →∙ Kℤ/2∙ (i +' n))
ΩKℤ/2→Kℤ/2-FunSpaceIso n i =
  isoToEquiv
   (compIso
    (post∘∙equiv ((isoToEquiv (invIso (Iso-EM-ΩEM+1 n))) , ΩEM+1→EM-refl n))
      (pre∘∙equiv
        (compEquiv∙ ((substEquiv' (λ x → fst (Ω (Kℤ/2∙ x)))
          ((+'-comm i (suc n) ∙ sym (+'-suc n i)) ∙ cong suc (+'-comm n i)))
          , substΩEM-refl ((+'-comm i (suc n) ∙ sym (+'-suc n i))
                       ∙ cong suc (+'-comm n i)))
      ((isoToEquiv (invIso (Iso-EM-ΩEM+1 (i +' n))))
      , ΩEM+1→EM-refl (i +' n)))))

Kℤ/2-FunSpaceIso↑ : (n i : ℕ) → (i < n)
  → (Kℤ/2∙ (suc n) →∙ Kℤ/2∙ (i +' (suc n)))
   ≃ (Kℤ/2∙ n →∙ Kℤ/2∙ (i +' n))
Kℤ/2-FunSpaceIso↑ n i p =
  compEquiv
    (deloopKℤ/2FunIso n i p)
    (ΩKℤ/2→Kℤ/2-FunSpaceIso n i)

-- Steenrod squares, by case distinction on i < n, i = n, i > n
Sqₖ∙-gen : (n i : ℕ) → Trichotomy i n → Kℤ/2∙ n →∙ Kℤ/2∙ (i +' n)
Sqₖ∙-gen zero zero p = id∙ _
Sqₖ∙-gen zero (suc i) p = (λ _ → 0ₖ (suc i)) , refl
Sqₖ∙-gen (suc n) zero p = id∙ _
fst (Sqₖ∙-gen (suc n) (suc i) (lt (zero , p))) x =
  substEM (cong (_+' (suc n)) (sym (cong predℕ p))) .fst
    (fib-deloop n .fst .fst x)
snd (Sqₖ∙-gen (suc n) (suc i) (lt (zero , p))) =
    cong (substEM (cong (_+' (suc n)) (sym (cong predℕ p))) .fst)
         (fib-deloop n .fst .snd)
  ∙ substEM0ₖ _
Sqₖ∙-gen (suc n) (suc i) (lt (suc x , p)) =
  invEq (Kℤ/2-FunSpaceIso↑ n (suc i) (x , cong predℕ p))
    (Sqₖ∙-gen n (suc i) (lt (x , cong predℕ p)))
fst (Sqₖ∙-gen (suc n) (suc i) (eq q)) x =
  substEM (cong (_+' (suc n))  (sym q)) .fst (cupℤ/2 (suc n) (suc n) x x)
snd (Sqₖ∙-gen (suc n) (suc i) (eq q)) =
    cong (substEM (cong (_+' (suc n))  (sym q)) .fst)
         (0ₖ-⌣ₖ (suc n) (suc n) (0ₖ (suc n)))
  ∙ substEM0ₖ _
Sqₖ∙-gen (suc n) (suc i) (gt q) = (λ _ → 0ₖ (suc (suc (i + n)))) , refl

-- Steenrod squares
Sqₖ∙ : {n : ℕ} (i : ℕ) → Kℤ/2∙ n →∙ Kℤ/2∙ (i +' n)
Sqₖ∙ {n = n} i = Sqₖ∙-gen n i (i ≟ n)

Sqₖ : {n : ℕ} (i : ℕ) → Kℤ/2 n → Kℤ/2 (i +' n)
Sqₖ i = Sqₖ∙ i .fst

-- On unreduced cohomology.
Sq : ∀ {ℓ} {A : Type ℓ} {n : ℕ} (i : ℕ)
  → coHom n ℤ/2 A → coHom (i +' n) ℤ/2 A
Sq i = ST.map λ f x → Sqₖ i (f x)

Sq-nat : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) {n : ℕ} (i : ℕ)
  → (x : coHom n ℤ/2 B)
  → coHomFun (i +' n) f (Sq i x) ≡ Sq i (coHomFun n f x)
Sq-nat f i = ST.elim (λ _ → isSetPathImplicit) λ f → refl

-- Reduced cohomology: postcompose a pointed representative with the square.
SqRed : ∀ {ℓ} {X : Pointed ℓ} {n : ℕ} (i : ℕ)
  → coHomRed n ℤ/2 X → coHomRed (i +' n) ℤ/2 X
SqRed {n = n} i = ST.map (Sqₖ∙ {n = n} i ∘∙_)

-- SqRed and Sq are the same operation after forgetting basepoints.
SqRed-forget : ∀ {ℓ} {X : Pointed ℓ} {n : ℕ} (i : ℕ)
  (x : coHomRed n ℤ/2 X)
  → ST.map fst (SqRed i x) ≡ Sq i (ST.map fst x)
SqRed-forget i = ST.elim (λ _ → isSetPathImplicit) λ f → refl
