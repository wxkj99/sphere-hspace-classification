{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.SuspCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Algebra.Ring using (Ring; Ring→AbGroup)
open import Cubical.HITs.Susp
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.CupProduct

open Iso
open PlusBis

-- Square bookkeeping for the meridian slide.  The right-hand null path
-- is adjusted at the common corner; no coherence between the two zero
-- laws is assumed.  Path induction gives an explicit filler.
pairing-square : ∀ {ℓA ℓD ℓE}
  {A : Type ℓA} {D : Type ℓD} {E : Type ℓE}
  (f : A → D → E) {a₀ a₁ : A} {d₀ d₁ : D}
  (p : a₀ ≡ a₁) (q : d₀ ≡ d₁) (z : E)
  (L : (d : D) → f a₀ d ≡ z)
  (R : (a : A) → f a d₁ ≡ z)
  → Square (L d₀) (R a₁ ∙ sym (R a₀) ∙ L d₁)
      (cong₂ f p q) refl
pairing-square f {a₀ = a₀} {d₀ = d₀} p q z =
  J (λ a₁ p → (d₁ : _) (q : d₀ ≡ d₁)
      (L : (d : _) → f a₀ d ≡ z)
      (R : (a : _) → f a d₁ ≡ z)
      → Square (L d₀) (R a₁ ∙ sym (R a₀) ∙ L d₁)
          (cong₂ f p q) refl)
    (λ d₁ q → J (λ d₁ q →
      (L : (d : _) → f a₀ d ≡ z)
      (R : (a : _) → f a d₁ ≡ z)
      → Square (L d₀) (R a₀ ∙ sym (R a₀) ∙ L d₁)
          (cong (f a₀) q) refl)
      (λ L R → sym (assoc (R a₀) (sym (R a₀)) (L d₀)
        ∙ cong (_∙ L d₀) (rCancel (R a₀))
        ∙ sym (lUnit (L d₀)))) q)
    p _ q

opaque
  SuspCupVanish : ∀ {ℓF ℓR} {F : Type ℓF} (R : Ring ℓR)
    (n m : ℕ)
    (a : Susp F → EM (Ring→AbGroup R) n)
    (d : Susp F → EM (Ring→AbGroup R) m)
    → a north ≡ 0ₖ n → d south ≡ 0ₖ m
    → Path (Susp F → EM (Ring→AbGroup R) (n +' m))
      (λ x → _⌣ₖ_ {G'' = R} {n = n} {m = m} (a x) (d x))
      (λ _ → 0ₖ {G = Ring→AbGroup R} (n +' m))
  SuspCupVanish {F = F} R n m a d aN dS = funExt h
    where
    cup : EM (Ring→AbGroup R) n → EM (Ring→AbGroup R) m
      → EM (Ring→AbGroup R) (n +' m)
    cup = _⌣ₖ_ {G'' = R} {n = n} {m = m}
    L : (y : EM (Ring→AbGroup R) m) → cup (a north) y ≡ 0ₖ (n +' m)
    L y = cong (λ x → cup x y) aN ∙ 0ₖ-⌣ₖ {G'' = R} n m y
    Q : (x : EM (Ring→AbGroup R) n) → cup x (d south) ≡ 0ₖ (n +' m)
    Q x = cong (cup x) dS ∙ ⌣ₖ-0ₖ {G'' = R} n m x
    h : (x : Susp F) → cup (a x) (d x) ≡ 0ₖ (n +' m)
    h north = L (d north)
    h south = Q (a south) ∙ sym (Q (a north)) ∙ L (d south)
    h (merid f i) j = pairing-square cup (cong a (merid f))
      (cong d (merid f)) (0ₖ (n +' m)) L Q i j

turn : ∀ {ℓ} {F : Type ℓ} → Susp F → Susp F
turn north = south
turn south = north
turn (merid f i) = merid f (~ i)

turn² : ∀ {ℓ} {F : Type ℓ} (x : Susp F) → turn (turn x) ≡ x
turn² north = refl
turn² south = refl
turn² (merid f i) = refl

opaque
  -- The paper's right-ordered identity, uniformly in the fibre.
  SuspCupSquare : ∀ {ℓF ℓR} {F : Type ℓF} (R : Ring ℓR) (n : ℕ)
    (c : Susp F → EM (Ring→AbGroup R) n) → c north ≡ 0ₖ n
    → (x : Susp F)
    → _⌣ₖ_ {G'' = R} {n = n} {m = n} (c x) (c x)
      ≡ _⌣ₖ_ {G'' = R} {n = n} {m = n} (c x) (c south)
  SuspCupSquare R n c cN x =
    cong (λ y → _⌣ₖ_ {G'' = R} {n = n} {m = n} (c x) y)
      (sym (sec (addIso n (c south)) (c x)))
    ∙ distrL⌣ₖ {G'' = R} n n (c x) (c x -ₖ c south) (c south)
    ∙ cong (λ y → _+ₖ_ {n = n +' n} y
        (_⌣ₖ_ {G'' = R} {n = n} {m = n} (c x) (c south)))
      (funExt⁻ (SuspCupVanish R n n c (λ x → c x -ₖ c south)
        cN (rCancelₖ n (c south))) x)
    ∙ lUnitₖ (n +' n) _

  -- The library's Thom map uses the other order.  Reverse the meridian
  -- slide rather than invoking graded commutativity or any multiplication
  -- law for the quaternionic H-space.
  SuspCupSquare-left : ∀ {ℓF ℓR} {F : Type ℓF} (R : Ring ℓR) (n : ℕ)
    (c : Susp F → EM (Ring→AbGroup R) n) → c north ≡ 0ₖ n
    → (x : Susp F)
    → _⌣ₖ_ {G'' = R} {n = n} {m = n} (c x) (c x)
      ≡ _⌣ₖ_ {G'' = R} {n = n} {m = n} (c south) (c x)
  SuspCupSquare-left R n c cN x =
    cong (λ y → _⌣ₖ_ {G'' = R} {n = n} {m = n} y (c x))
      (sym (sec (addIso n (c south)) (c x)))
    ∙ distrR⌣ₖ {G'' = R} n n (c x -ₖ c south) (c south) (c x)
    ∙ cong (λ y → _+ₖ_ {n = n +' n} y
        (_⌣ₖ_ {G'' = R} {n = n} {m = n} (c south) (c x))) vanishes
    ∙ lUnitₖ (n +' n) _
    where
    vanishes : _⌣ₖ_ {G'' = R} {n = n} {m = n} (c x -ₖ c south) (c x)
      ≡ 0ₖ (n +' n)
    vanishes = cong (λ y → _⌣ₖ_ {G'' = R} {n = n} {m = n}
        (c y -ₖ c south) (c y)) (sym (turn² x))
      ∙ funExt⁻ (SuspCupVanish R n n
        (λ y → c (turn y) -ₖ c south) (λ y → c (turn y))
        (rCancelₖ n (c south)) cN) (turn x)
