{-# OPTIONS --safe --lossy-unification #-}
module LW.StablePolynomialPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (1ₖ-⌣ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (+'-suc₁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import LW.Steenrod.SumTemp2 using
  (⌣ₖ₂ ; ⌣ₖ₂' ; expEM₁ ; distrL⌣ₖ₂' ; assoc⌣ₖ₂' ; sum-helper≤ ; sum-helper≤-suc)
open import LW.CohBase
open import LW.CohKunneth using (Coeffsˣ)
open import LW.StableAlgebra
open import LW.StablePolynomialBase public
open PlusBis

private
  variable
    ℓ ℓ' : Level
    W Z : Type ℓ

-- Ordinary-addition cup degree. This is the same cup product, with the
-- already checked +'≡+ transport; it is still an operation on classes.
cupP : (n m : ℕ) → H n Z → H m Z → H (n + m) Z
cupP n m = ST.rec2 squash₂ λ f g → ∣ (λ z → ⌣ₖ₂' n m (f z) (g z)) ∣₂

opaque
  cupP-raise : (n : ℕ) (u : H 1 Z) (a : H n Z) → cupP 1 n u a ≡ raise n u a
  cupP-raise {Z = Z} n = ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
    cong ∣_∣₂ (funExt λ (z : Z) →
      cong (λ p → subst (EM ℤ/2) p (⌣ₖ₂ {n = 1} {m = n} (f z) (g z)))
        (isSetℕ _ _ (+'≡+ 1 n) (+'-suc₁ n))
      ∙ raiseEM-subst n (f z) (g z))
    ∙ sym (raise-rep {W = Z} n f g)

  cupP-add : (n m : ℕ) (u : H n Z) (a b : H m Z)
    → cupP n m u (a +ₕ b) ≡ cupP n m u a +ₕ cupP n m u b
  cupP-add n m = ST.elim3 (λ _ _ _ → isSetPathImplicit) λ f g h →
    cong ∣_∣₂ (funExt λ z → distrL⌣ₖ₂' n m (f z) (g z) (h z))

  cupP-assoc-one : (k d : ℕ) (u : H 1 Z) (b : H k Z) (a : H d Z)
    → cupP 1 (k + d) u (cupP k d b a) ≡ cupP (suc k) d (cupP 1 k u b) a
  cupP-assoc-one k d = ST.elim3 (λ _ _ _ → isSetPathImplicit) λ f g h →
    cong ∣_∣₂ (funExt λ z → assoc⌣ₖ₂' 1 k d (f z) (g z) (h z))

pack : (N : ℕ) → ((d : ℕ) → H d W) → Coeffsˣ N W
pack zero g = g zero
pack {W = W} (suc N) g = pack {W = W} N g , g (suc N)

-- Generic finite sums; no cohomology representatives are used by these laws.
opaque
  finite-cong : {A : Type ℓ} (m : ℕ) (f g : (d : ℕ) → d ≤ m → A)
    (plus : A → A → A) → ((d : ℕ) (p : d ≤ m) → f d p ≡ g d p)
    → (k : ℕ) (p : k ≤ m)
    → sum-helper≤ m f plus k p ≡ sum-helper≤ m g plus k p
  finite-cong m f g plus agree zero p = agree zero p
  finite-cong m f g plus agree (suc k) p =
    cong₂ plus (finite-cong m f g plus agree k (≤-trans (1 , refl) p)) (agree (suc k) p)

  finite-map : {A : Type ℓ} {B : Type ℓ'} (m : ℕ)
    (f : (d : ℕ) → d ≤ m → A) (plusA : A → A → A) (plusB : B → B → B)
    (h : A → B) → ((a b : A) → h (plusA a b) ≡ plusB (h a) (h b))
    → (k : ℕ) (p : k ≤ m)
    → h (sum-helper≤ m f plusA k p)
      ≡ sum-helper≤ m (λ d p → h (f d p)) plusB k p
  finite-map m f plusA plusB h hom zero p = refl
  finite-map m f plusA plusB h hom (suc k) p =
    hom (sum-helper≤ m f plusA k (≤-trans (1 , refl) p)) (f (suc k) p)
    ∙ cong₂ plusB (finite-map m f plusA plusB h hom k (≤-trans (1 , refl) p)) refl

module PolynomialClass {ℓ : Level} {W : Type ℓ} (g : (d : ℕ) → H d W) where
  private
    A : ℕ → Type ℓ
    A n = H n (RP × W)

  power : (k : ℕ) → A k
  power k = ∣ (λ (xw : RP × W) → expEM₁ (fst xw) k) ∣₂

  term : (n d : ℕ) → d ≤ n → A n
  term n d (k , p) = subst A p (cupP k d (power k) (pullH d snd (g d)))

  polynomial : (n : ℕ) → A n
  polynomial n = sum-helper≤ n (term n) (_+ₕ_ {n = n} {G = ℤ/2} {A = RP × W}) n (0 , refl)

  opaque
    power-suc : (k : ℕ) → power (suc k) ≡ cupP 1 k (u {W = W}) (power k)
    power-suc k = refl

    power-zero-left : (d : ℕ) (a : A d) → cupP zero d (power zero) a ≡ a
    power-zero-left d = ST.elim (λ _ → isSetPathImplicit) λ f →
      cong ∣_∣₂ (funExt λ (xw : RP × W) →
        transportRefl (⌣ₖ₂ {n = zero} {m = d} (expEM₁ (fst xw) zero) (f xw))
        ∙ 1ₖ-⌣ₖ {G'' = ℤ/2Ring} d (f xw))

    last-term : (n : ℕ) → term n n (0 , refl) ≡ pullH n snd (g n)
    last-term n = transportRefl (cupP zero n (power zero) (pullH n snd (g n)))
      ∙ power-zero-left n (pullH n snd (g n))

    shift-term : (n d : ℕ) (p : d ≤ n)
      → cupP 1 n (u {W = W}) (term n d p)
        ≡ term (suc n) d (≤-trans p (1 , refl))
    shift-term n d (k , p) =
      sym (substCommSlice A (A ∘ suc) (λ r → cupP 1 r (u {W = W})) p
        (cupP k d (power k) (pullH d snd (g d))))
      ∙ cong (subst A (cong suc p))
          (cupP-assoc-one k d (u {W = W}) (power k) (pullH d snd (g d))
            ∙ cong (λ z → cupP (suc k) d z (pullH d snd (g d))) (sym (power-suc k)))
      ∙ cong (term (suc n) d)
          (isProp≤ (suc k , cong suc p) (≤-trans (k , p) (1 , refl)))

    raise-polynomial : (n : ℕ)
      → raise n (u {W = W}) (polynomial n)
        ≡ sum-helper≤ (suc n) (term (suc n))
          (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W}) n
          (≤-trans (1 , refl) (0 , refl))
    raise-polynomial n = sym (cupP-raise n (u {W = W}) (polynomial n))
      ∙ finite-map n (term n) (_+ₕ_ {n = n} {G = ℤ/2} {A = RP × W})
          (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W})
          (cupP 1 n (u {W = W})) (cupP-add 1 n (u {W = W})) n (0 , refl)
      ∙ finite-cong n (λ d p → cupP 1 n (u {W = W}) (term n d p))
          (λ d p → term (suc n) d (≤-trans p (1 , refl)))
          (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W}) (shift-term n) n (0 , refl)
      ∙ sum-helper≤-suc n (term (suc n))
          (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W}) n (0 , refl)
      ∙ cong (sum-helper≤ (suc n) (term (suc n))
          (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W}) n)
          (isProp≤ {m = n} {n = suc n}
            (≤-trans {k = n} {m = n} {n = suc n} (0 , refl) (1 , refl))
            (≤-trans {k = n} {m = suc n} {n = suc n} (1 , refl) (0 , refl)))

    horner-polynomial : (n : ℕ) → eval {W = W} n (pack {W = W} n g) ≡ polynomial n
    horner-polynomial zero = sym (last-term zero)
    horner-polynomial (suc n) =
      cong₂ (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W})
        (cong (raise n (u {W = W})) (horner-polynomial n) ∙ raise-polynomial n)
        (sym (last-term (suc n)))
