{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.SqZeroZerothTorus where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Empty using (⊥)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Univalence
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool ; true ; false ; not ; notEquiv)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout
open import Cubical.HITs.SmashProduct
open import Cubical.HITs.EilenbergMacLane1 using (emloop)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import LW.Compat using (RP∞' ; RP∞'∙ ; EM₁-ℤ/2→RP∞' ; inlR ; inrR ; pushR)
open import LW.RPn.Unordered using (UnordJoinR)
open import LW.Steenrod.Base using (S ; SteenrodFun ; ∑RP∞'const ; SteenrodFunBool)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.CohBase using (totalEM)
import LW.Steenrod.Zeroth as Z
import LW.SqZeroZerothGeometry as G

private
  E₁ = EM ℤ/2 1
  E₂ = EM ℤ/2 2
  C = Z.Suspσ G.A
  C∙ = Z.Suspσ∙ G.A

open import LW.SqZeroZerothTorusCore
open import LW.SqZeroZerothCoefficientCore using (degree-subst-id)

-- This endpoint comparison is at the level of the full pointed smash
-- maps, not merely their binary functions.
private
  swapInput : (a b : E₁) → input i1 a b ≡ input i0 b a
  swapInput a b k true = b
  swapInput a b k false = a

  swapZero : PathP (λ k → swapInput (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1) k ≡ (λ _ → 0ₖ {G = ℤ/2} 1))
    (input-constant i1 (0ₖ {G = ℤ/2} 1)) (input-constant i0 (0ₖ {G = ℤ/2} 1))
  swapZero k j true = 0ₖ {G = ℤ/2} 1
  swapZero k j false = 0ₖ {G = ℤ/2} 1

  swapConstant : (a : E₁)
    → PathP (λ k → swapInput a a k ≡ (λ _ → a))
      (input-constant i1 a) (input-constant i0 a)
  swapConstant a k j true = a
  swapConstant a k j false = a

  eBinary : (k : I) → E₁ → E₁ → E₂
  eBinary k a b = normalS (RP∞'∙ ℓ-zero) (swapInput a b k)

  eLeft : (k : I) (b : E₁) → eBinary k (0ₖ {G = ℤ/2} 1) b ≡ 0ₖ {G = ℤ/2} 2
  eLeft k b = normalS-zero (RP∞'∙ ℓ-zero) (swapInput (0ₖ {G = ℤ/2} 1) b k)
    (inlR (false , refl))

  eRight : (k : I) (a : E₁) → eBinary k a (0ₖ {G = ℤ/2} 1) ≡ 0ₖ {G = ℤ/2} 2
  eRight k a = normalS-zero (RP∞'∙ ℓ-zero) (swapInput a (0ₖ {G = ℤ/2} 1) k)
    (inlR (true , refl))

  eBoth : (k : I) → eLeft k (0ₖ {G = ℤ/2} 1) ≡ eRight k (0ₖ {G = ℤ/2} 1)
  eBoth k = cong (normalS-zero (RP∞'∙ ℓ-zero) (swapInput (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1) k))
    (pushR (false , refl) (λ x j → swapZero k j x) refl
      ∙ sym (pushR (true , refl) (λ x j → swapZero k j x) refl))

  endpointMap : (k : I) → C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2
  endpointMap k = mkSmash (eBinary k) (eLeft k) (eRight k) (eBoth k)

  endpoint₁ : M i1 ≡ endpointMap i1
  endpoint₁ k = endpointMap k

  reversedBoth : eBoth i1 ≡ sym (both i0)
  reversedBoth = cong
    (cong (normalS-zero (RP∞'∙ ℓ-zero) (input i0 (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1))))
    (sym (symDistr (arm-a i0) (sym (arm-b i0))))

  endpoint₂ : endpointMap i1 ≡ Z.makeComm (M i0)
  fst (endpoint₂ k) (inl _) = 0ₖ {G = ℤ/2} 2
  fst (endpoint₂ k) (inr (a , b)) = binary i0 (G.γ b) (G.γ a)
  fst (endpoint₂ k) (push (inl a) j) = left i0 (G.γ a) (~ j)
  fst (endpoint₂ k) (push (inr b) j) = right i0 (G.γ b) (~ j)
  fst (endpoint₂ k) (push (push _ i) j) = reversedBoth k (~ i) (~ j)
  snd (endpoint₂ k) = refl

S-swap-path : M i0 ≡ Z.makeComm (M i0)
S-swap-path = (λ t → M t) ∙ (endpoint₁ ∙ endpoint₂)

-- Nullity of the original S loop implies nullity of the diagonal of
-- this full pointed smash path. All endpoint corrections are included.
private
  moving-diagonal : (k : I) (a : E₁)
    → normalS (RP∞'∙ ℓ-zero) (input-constant i0 a k)
      ≡ normalS (RP∞'∙ ℓ-zero) (input-constant i1 a k)
  moving-diagonal k a t = normalS (X-loop t) (input-constant t a k)

  endpoint-diagonal : (k : I) (a : E₁)
    → normalS (RP∞'∙ ℓ-zero) (input-constant i1 a k)
      ≡ normalS (RP∞'∙ ℓ-zero) (input-constant i0 a k)
  endpoint-diagonal k a t = normalS (RP∞'∙ ℓ-zero) (swapConstant a t k)

  closed-diagonal : (k : I) (a : E₁)
    → normalS (RP∞'∙ ℓ-zero) (input-constant i0 a k)
      ≡ normalS (RP∞'∙ ℓ-zero) (input-constant i0 a k)
  closed-diagonal k a = moving-diagonal k a ∙ endpoint-diagonal k a

opaque
  eval-composition₃ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy}
    (f : X → Y) {a b c d : X} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    → cong f (p ∙ (q ∙ r)) ≡ cong f p ∙ (cong f q ∙ cong f r)
  eval-composition₃ f p q r = cong-∙ f p (q ∙ r)
    ∙ cong (cong f p ∙_) (cong-∙ f q r)

  eval-double-composition : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy}
    (f : X → Y) {a b c d : X} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d)
    → cong f (p ∙∙ q ∙∙ r) ≡ cong f p ∙∙ cong f q ∙∙ cong f r
  eval-double-composition f p q r = cong-∙∙ f p q r

  null-conjugate : ∀ {ℓ} {X : Type ℓ} {x y : X}
    (p : x ≡ y) (q : x ≡ x) → q ≡ refl → sym p ∙∙ q ∙∙ p ≡ refl
  null-conjugate p q z = cong (λ r → sym p ∙∙ r ∙∙ p) z ∙ ∙∙lCancel p

  closed-diagonal-null : (a : E₁) → moving-diagonal i1 a ≡ refl
    → closed-diagonal i0 a ≡ refl
  closed-diagonal-null a z = G.loop-square-null
    (λ k → normalS (RP∞'∙ ℓ-zero) (input-constant i0 a (~ k)))
    (closed-diagonal i1 a) (closed-diagonal i0 a)
    (λ i j → closed-diagonal (~ j) a i)
    (sym (rUnit (moving-diagonal i1 a)) ∙ z)

  S-loop-null→diagonal-null :
    ((y : E₁) → cong (λ u → totalEM 1 u y)
      (emloop (RingStr.1r (snd ℤ/2Ring))) ≡ refl)
    → (a : C) → Z.P1 G.A (EM∙ ℤ/2 2) (M i0) S-swap-path a ≡ refl
  S-loop-null→diagonal-null z a =
    eval-composition₃ ev (λ t → M t) endpoint₁ endpoint₂
    ∙ cong (moving-diagonal i0 (G.γ a) ∙_)
        (sym (rUnit (endpoint-diagonal i0 (G.γ a))))
    ∙ closed-diagonal-null (G.γ a) (normalS-loop-null z (G.γ a))
    where
    ev : (C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2) → E₂
    ev f = fst f (inr (a , a))

opaque
  base-cup : (f : Bool → E₁)
    → S (RP∞'∙ ℓ-zero) (λ _ → 1) f ≡ ⌣ₖ₂ {n = 1} {m = 1} (f true) (f false)
  base-cup f = SteenrodFunBool (λ _ → 1) f

opaque
  normalS-Bool : (f : Bool → E₁)
    → normalS (RP∞'∙ ℓ-zero) f ≡ ⌣ₖ₂ {n = 1} {m = 1} (f true) (f false)
  normalS-Bool f = normalS-β (RP∞'∙ ℓ-zero) f
    ∙ degree-subst-id 2 (∑RP∞'const (RP∞'∙ ℓ-zero) 1)
        (S (RP∞'∙ ℓ-zero) (λ _ → 1) f)
    ∙ base-cup f

opaque
  M₀-cup : M i0 ≡ G.F
  M₀-cup = ⋀→∙Homogeneous≡ (isHomogeneousEM 2)
    (λ a b → normalS-Bool (input i0 (G.γ a) (G.γ b)))

private
  swapMap : (C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2) → (C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2)
  swapMap = Z.makeComm {A = C∙} {B = C∙} {C = EM∙ ℤ/2 2}

opaque
  Fc-from-S : G.F ≡ Z.makeComm G.F
  Fc-from-S = sym M₀-cup ∙∙ S-swap-path ∙∙ cong swapMap M₀-cup

  Fc-from-S-β : Fc-from-S ≡ (sym M₀-cup ∙∙ S-swap-path ∙∙ cong swapMap M₀-cup)
  Fc-from-S-β = refl

opaque
  Fc-from-S-null :
    ((y : E₁) → cong (λ u → totalEM 1 u y)
      (emloop (RingStr.1r (snd ℤ/2Ring))) ≡ refl)
    → (a : C) → Z.P1 G.A (EM∙ ℤ/2 2) G.F Fc-from-S a ≡ refl
  Fc-from-S-null z a = cong (cong ev) Fc-from-S-β
    ∙ eval-double-composition ev (sym M₀-cup) S-swap-path (cong swapMap M₀-cup)
    ∙ null-conjugate (cong ev M₀-cup) (cong ev S-swap-path)
        (S-loop-null→diagonal-null z a)
    where
    ev : (C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2) → E₂
    ev f = fst f (inr (a , a))

  S-loop-nontrivial :
    ((y : E₁) → cong (λ u → totalEM 1 u y)
      (emloop (RingStr.1r (snd ℤ/2Ring))) ≡ refl) → ⊥
  S-loop-nontrivial z = G.P1-family-nontrivial λ a →
    sym (cong (λ p → Z.P1 G.A (EM∙ ℤ/2 2) G.F p a) (G.Fc-unique Fc-from-S))
    ∙ Fc-from-S-null z a
