-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/Cohomology/EilenbergMacLane/Steenrod/sum-temp2.agda
-- Adapted to our library version.
{-# OPTIONS --safe --lossy-unification #-}

module LW.Steenrod.SumTemp2 where

open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Gysin
open import Cubical.Cohomology.EilenbergMacLane.Rings.RPinf
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf

open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.CupProductTensor
  renaming (_⌣ₖ_ to _⌣ₖ⊗_ ; ⌣ₖ-0ₖ to ⌣ₖ-0ₖ⊗ ; 0ₖ-⌣ₖ to 0ₖ-⌣ₖ⊗)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.GradedCommTensor
  hiding (⌣ₖ-comm)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Order2

open import Cubical.Functions.Morphism
open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv.HalfAdjoint
open import Cubical.Foundations.Univalence

open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation as TR
open import Cubical.HITs.Sn hiding (S)
open import Cubical.HITs.Pushout
open import Cubical.HITs.EilenbergMacLane1
open import Cubical.HITs.Susp
open import Cubical.HITs.S1
open import Cubical.HITs.RPn
open import LW.Compat
open import LW.RPn.Unordered
open import LW.RPn.JoinFubini
open import Cubical.HITs.Join
open import Cubical.HITs.SmashProduct hiding (SmashAdjIso)

open import Cubical.Data.Empty as ⊥
open import Cubical.Relation.Nullary

open import Cubical.Data.Unit
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool hiding (_≤_)

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Ring
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.AbGroup.Instances.IntMod

open import Cubical.Data.Fin.Arithmetic
open import Cubical.Data.Fin.Base

open RingStr renaming (_+_ to _+r_)
open PlusBis

open Iso

lastˣ : ∀ {ℓ} (A : ℕ → Type ℓ) (n : ℕ) → A ˣ n → A n
lastˣ A zero x = x
lastˣ A (suc n) x = snd x

projˣ : ∀ {ℓ} (A : ℕ → Type ℓ) (n m : ℕ) (p : m ≤ n) → A ˣ n → A m
projˣ A n m (zero , p) x = subst A (sym p) (lastˣ A n x)
projˣ A zero m (suc diff , p) x = ⊥.rec (snotz p)
projˣ A (suc n) m (suc diff , p) (x , y) = projˣ A n m (diff , cong predℕ p) x

open import Cubical.Data.FinData.DepFinVec
open import Cubical.Data.Vec.DepVec
open import Cubical.Induction.WellFounded

module _ {ℓ} {A : Type ℓ} (m : ℕ) (f : (n : ℕ) → n ≤ m → A) (plusA : A → A → A) where
  sum-helper≤ : (n : ℕ) → n ≤ m  → A
  sum-helper≤ zero p = f zero p
  sum-helper≤ (suc n) p = plusA (sum-helper≤ n (≤-trans (1 , refl) p)) (f (suc n) p)

  sum≤ : A
  sum≤ = sum-helper≤ m (0 , refl)

sum-helper<-eq : ∀ {ℓ} {A : Type ℓ} (m : ℕ) (f g : (n : ℕ) → n ≤ m → A) (plusA : A → A → A)
  → ((t : ℕ) (q : t < m) → f t (<-weaken q) ≡ g t (<-weaken q))
  → (k : ℕ) (p : k < m) (q s : _)
  → sum-helper≤ m f plusA k q
   ≡ sum-helper≤ m g plusA k s
sum-helper<-eq m f g plusA indfg zero p q s =
  sym (cong (f zero) (Cubical.Data.Nat.Order.isProp≤ _ _))
  ∙∙ indfg zero p
  ∙∙ cong (g zero) (Cubical.Data.Nat.Order.isProp≤ _ _)
sum-helper<-eq m f g plusA indfg (suc k) p q s =
  cong₂ plusA (sum-helper<-eq m f g plusA indfg k (≤-trans (1 , refl) p) _ _)
              (sym (cong (f (suc k)) (Cubical.Data.Nat.Order.isProp≤ _ _))
  ∙∙ indfg (suc k) p
  ∙∙ cong (g (suc k)) (Cubical.Data.Nat.Order.isProp≤ _ _))

finFun↓ : ∀ {ℓ} {A : Type ℓ} (m : ℕ) (f : (n : ℕ) → n ≤ m → A) (0A : A)
  → (n₁ : ℕ) → n₁ ≤ suc m → A 
finFun↓ m f 0A n (zero , p) = 0A
finFun↓ m f 0A n (suc diff , p) = f n (diff , cong predℕ p)

finFun↓≡ : ∀ {ℓ} {A : Type ℓ} (m : ℕ) (f : (n : ℕ) → n ≤ m → A) (0A : A)
  (n  : ℕ) (p : n ≤ m)
  → finFun↓ m f 0A n (≤-trans p (1 , refl)) ≡ f n p
finFun↓≡ m f 0A n (diff , p) = cong (finFun↓ m f 0A n)
  (Cubical.Data.Nat.Order.isProp≤ (≤-trans (diff , p) (1 , refl))
    (suc diff , cong suc p))

module _ {ℓ} {A B C : Type ℓ} (m : ℕ) (f : (n : ℕ) → n ≤ m → A) (0A : A)
  (plusA : A → A → A)
  (plusC : C → C → C)
  (l : (b : B) (a : A) → C)
  (l-distr : (b : B) (a1 a2 : A) → plusC (l b a1) (l b a2) ≡ l b (plusA a1 a2)) 
  (b : B)
  where

  distrL-sum-helper≤ : (n : ℕ) (r : n ≤ m)
    → sum-helper≤ (suc m) (λ n p → l b (finFun↓ m f 0A n p)) plusC n (≤-trans r (1 , refl))
    ≡  l b (sum-helper≤ m f plusA n r)
  distrL-sum-helper≤ zero r = cong (l b) (finFun↓≡ m f 0A zero r)
  distrL-sum-helper≤ (suc n) r =
    cong₂ plusC
      (cong (sum-helper≤ (suc m) (λ n₁ p → l b (finFun↓ m f 0A n₁ p)) plusC n)
            (Cubical.Data.Nat.Order.isProp≤ _ _)
          ∙ distrL-sum-helper≤ n (≤-trans (1 , refl) r))
          (cong (l b) (finFun↓≡ m f 0A (suc n) r))
    ∙ l-distr b _ _

⌣ₖ₂ : {n m : ℕ} → EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n +' m)
⌣ₖ₂ = _⌣ₖ_ {G'' = ℤ/2Ring}

⌣ₖ₂' : (n m : ℕ) → EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n + m)
⌣ₖ₂' n m x y = subst (EM ℤ/2) (+'≡+ n m) (⌣ₖ₂ {n = n} {m} x y)

substComp⌣ₖ : ∀ {ℓ} {R : Ring ℓ} (n m n' : ℕ) (p : n ≡ n') (m' : ℕ) (q : m ≡ m')
  (r : (n +' m) ≡ (n' +' m'))
  (x : EM (Ring→AbGroup R) n) (y : EM (Ring→AbGroup R) m)
  → _⌣ₖ_ {G'' = R} {n = n'} {m'}
          (subst (EM (Ring→AbGroup R)) p x)
          ((subst (EM (Ring→AbGroup R)) q y))
  ≡ subst (EM (Ring→AbGroup R)) r (_⌣ₖ_ {G'' = R} {n = n} {m} x y)
substComp⌣ₖ {R = R} n m = J> (J> λ r x y
  → cong₂ (_⌣ₖ_ {G'' = R} {n = n} {m}) (transportRefl x) (transportRefl y)
  ∙ sym (transportRefl _)
  ∙ cong (λ p → subst (EM (Ring→AbGroup R)) p (_⌣ₖ_ {G'' = R} {n = n} {m} x y))
         (isSetℕ _ _ refl r))

distrL⌣ₖ₂' : (n m : ℕ) (x : EM ℤ/2 n) (y z : EM ℤ/2 m)
  → ⌣ₖ₂' n m x (y +ₖ z) ≡ (⌣ₖ₂' n m x y) +ₖ (⌣ₖ₂' n m x z) 
distrL⌣ₖ₂' n m x y z =
  cong (subst (EM ℤ/2) (+'≡+ n m)) (distrL⌣ₖ n m x y z)
  ∙ λ i → transp (λ j → EM ℤ/2 (+'≡+ n m (i ∨ j))) i
            (transp (λ j → EM ℤ/2 (+'≡+ n m (i ∧ j))) (~ i) (⌣ₖ₂ x y)
          +ₖ transp (λ j → EM ℤ/2 (+'≡+ n m (i ∧ j))) (~ i) (⌣ₖ₂ x z))

assoc⌣ₖ₂' : (n m k : ℕ) (x : EM ℤ/2 n) (y : EM ℤ/2 m) (z : EM ℤ/2 k)
  → PathP (λ i → EM ℤ/2 (+-assoc n m k i))
           (⌣ₖ₂' n (m + k) x (⌣ₖ₂' m k y z))
           (⌣ₖ₂' (n + m) k (⌣ₖ₂' n m x y) z)
assoc⌣ₖ₂' n m k x y z =
  toPathP (sym (substComposite (EM ℤ/2) (+'≡+ n (m + k)) (+-assoc n m k)
               _)
        ∙ (cong (subst (EM ℤ/2) (+'≡+ n (m + k) ∙ +-assoc n m k))
            (cong (λ x → (⌣ₖ₂ {n = n} {m + k} x (⌣ₖ₂' m k y z)))
              (sym (transportRefl x))
          ∙ (substComp⌣ₖ _ _ _ refl _ (+'≡+ m k)
              (cong (n +'_) (+'≡+ m k)) x (⌣ₖ₂ {n = m} {k} y z)))
        ∙ sym (substComposite (EM ℤ/2) (cong (n +'_) (+'≡+ m k)) (+'≡+ n (m + k) ∙ +-assoc n m k)
               _))
        ∙ cong (subst (EM ℤ/2) (cong (n +'_) (+'≡+ m k) ∙ +'≡+ n (m + k) ∙ +-assoc n m k))
               (sym (subst⁻Subst (EM ℤ/2) (+'-assoc n m k) _)
               ∙ cong (subst (EM ℤ/2) (sym (+'-assoc n m k)))
                 (sym (assoc⌣ₖ {G'' = ℤ/2Ring} n m k x y z)))
        ∙ sym (substComposite (EM ℤ/2) (sym (+'-assoc n m k))
            (cong (n +'_) (+'≡+ m k) ∙ +'≡+ n (m + k) ∙ +-assoc n m k) _)
        ∙ (cong (λ p → subst (EM ℤ/2) p
                         (⌣ₖ₂ {n = n +' m} {m = k}
                          (⌣ₖ₂ {n = n} {m = m} x y) z)) (isSetℕ _ _ _ _)
         ∙ substComposite (EM ℤ/2) (cong (_+' k) (+'≡+ n m)) (+'≡+ (n + m) k) _)
        ∙ cong (subst (EM ℤ/2) (+'≡+ (n + m) k))
            (sym (substComp⌣ₖ _ _ _ (+'≡+ n m) _ refl
               (cong (_+' k) (+'≡+ n m)) (⌣ₖ₂ {n = n} {m} x y) z)
           ∙ cong₂ (⌣ₖ₂ {n = n + m} {k}) refl (transportRefl z)))

sum : ∀ {ℓ} {A : ℕ → Type ℓ}
  → (plusA : {n : ℕ} → A n → A n → A n)
  → (mult : (n m : ℕ) → A n → A m → A (n + m))
  → (f g : (n : ℕ) → A n)
  → (k : ℕ) → A k
sum {A = A} plusA mult f g k = sum≤ {A = A k} k
  (λ p r → subst A (snd r) (mult (fst r) p (f (fst r)) (g p))) plusA

flip¬≤ : (n : ℕ) (x : Fin (suc n)) → n ∸ (fst x) < suc n
flip¬≤ n (zero , p) = 0 , refl
flip¬≤ zero (suc x , p) = 0 , refl
flip¬≤ (suc n) (suc x , p) =
  <-trans (flip¬≤ n (x , p)) (0 , refl)

flipFin : (n : ℕ) → Fin (suc n) → Fin (suc n)
flipFin n x = (n ∸ (fst x)) , <→<ᵇ (flip¬≤ n x)

flipIdemP : (n : ℕ) (x : _) → flipFin n (flipFin n x) ≡ x
flipIdemP n (x , q) = Σ≡Prop (λ _ → isPropBool→Type)
  (cong (λ n → n ∸ (n ∸ x)) (cong predℕ (sym p ∙ +-suc y x))
  ∙ cong (y + x ∸_) (+∸ y x)
  ∙ ∸+ x y)
  where
  y = fst (<ᵇ→< q)
  p = snd (<ᵇ→< q)

flipFin' : (n : ℕ) → (Σ[ m ∈ ℕ ] (m ≤ n)) → (Σ[ m ∈ ℕ ] (m ≤ n))
flipFin' n (x , p) = t .fst , snd t .fst
  , cong predℕ (sym (+-suc (fst (snd t)) (fst t)) ∙ (snd t .snd))
  where
  t′ = flipFin n (x , <→<ᵇ (fst p , +-suc (fst p) x ∙ cong suc (snd p)))
  t : Σ[ m ∈ ℕ ] (m < suc n)
  t = fst t′ , <ᵇ→< (snd t′)

flipFin'idemP : (n : ℕ) → (x : Σ[ m ∈ ℕ ] (m ≤ n)) → flipFin' n (flipFin' n x) ≡ x
flipFin'idemP n (x , p) = Σ≡Prop (λ _ → Cubical.Data.Nat.Order.isProp≤)
  (cong fst (flipIdemP n (x , <→<ᵇ (fst p , +-suc (fst p) x ∙ cong suc (snd p)))))

flipFinIso' : (n : ℕ) → Iso (Σ[ m ∈ ℕ ] (m ≤ n)) (Σ[ m ∈ ℕ ] (m ≤ n))
fun (flipFinIso' n) = flipFin' n
inv (flipFinIso' n) = flipFin' n
sec (flipFinIso' n) = flipFin'idemP n
ret (flipFinIso' n) = flipFin'idemP n

sum-helper≤-suc : ∀ {ℓ} {A : Type ℓ} (m : ℕ)
  (f : (n : ℕ) → n ≤ (suc m) → A) (plusA : A → A → A)
  (k : ℕ) (p : k ≤ m)
  → (sum-helper≤ {A = A} m (λ n p → f n (≤-trans p (1 , refl))) plusA k p)
   ≡ sum-helper≤ {A = A} (suc m) f plusA k (≤-trans p (1 , refl))
sum-helper≤-suc m f plusA zero p = refl
sum-helper≤-suc m f plusA (suc k) p =
  cong₂ plusA (sum-helper≤-suc m f plusA k
    (≤-trans (1 , (λ _ → suc k)) p)
     ∙ cong (sum-helper≤ (suc m) f plusA k) (Cubical.Data.Nat.Order.isProp≤ _ _))
    refl

RP→EM-ℤ/2-CharacIso' : (n : ℕ)
  → Iso (EM ℤ/2 1 → EM ℤ/2 n)
         (ΠDepFinVec (EM∙ ℤ/2) n)
RP→EM-ℤ/2-CharacIso' zero = compIso RP→Charac₀ (invIso (ΠDepFinVec≅× zero (EM∙ ℤ/2)))
RP→EM-ℤ/2-CharacIso' (suc n) =
  compIso (EM→-charac {A = EM∙ ℤ/2 1} (suc n))
   (compIso Σ-swap-Iso
     (compIso (prodIso idIso (compIso (invIso (equivToIso (⌣RP∞''Equiv n)))
       (RP→EM-ℤ/2-CharacIso' n)))
         (invIso (ΠDepFinVec-ind n (EM∙ ℤ/2)))))

expEM₁ : (x : EM ℤ/2 1) → (n : ℕ) → EM ℤ/2 n
expEM₁ x zero = fone
expEM₁ x (suc n) = ⌣ₖ₂' 1 n x (expEM₁ x n)
