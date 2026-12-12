{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.SqZeroZerothTorusCore where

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
open import LW.Steenrod.Base using (S ; SteenrodFun ; ∑RP∞' ; ∑RP∞'const ; SteenrodFunBool)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.CohBase using (totalEM)
import LW.Steenrod.Zeroth as Z
import LW.SqZeroZerothGeometry as G

private
  E₁ = EM ℤ/2 1
  E₂ = EM ℤ/2 2
  C = Z.Suspσ G.A
  C∙ = Z.Suspσ∙ G.A

select : E₁ → E₁ → Bool → E₁
select a b true = a
select a b false = b

select-constant : (a : E₁) (b : Bool) → select a a b ≡ a
select-constant a true = refl
select-constant a false = refl

opaque
  eval-null-structure : {D B : Type} (b : B) (W : D → Type)
    (t : Σ[ f ∈ (D → B) ] ((d : D) → W d → f d ≡ b))
    (d : D) → W d → fst t d ≡ b
  eval-null-structure b W t d w = snd t d w

opaque
  rawS-zero : (X : RP∞' ℓ-zero) (f : fst X → E₁)
    → UnordJoinR X (λ x → f x ≡ 0ₖ {G = ℤ/2} 1)
    → S X (λ _ → 1) f ≡ 0ₖ {G = ℤ/2} (∑RP∞' X (λ _ → 1))
  rawS-zero X f w = eval-null-structure
    (0ₖ {G = ℤ/2} (∑RP∞' X (λ _ → 1)))
    (λ g → UnordJoinR X (λ x → g x ≡ 0ₖ {G = ℤ/2} 1))
    (SteenrodFun X (λ _ → 1)) f w

  normalize-zero : (n : ℕ) (p : n ≡ 2) (x : EM ℤ/2 n)
    → x ≡ 0ₖ {G = ℤ/2} n → subst (EM ℤ/2) p x ≡ 0ₖ {G = ℤ/2} 2
  normalize-zero n p x q = cong (subst (EM ℤ/2) p) q
    ∙ subst-EM-0ₖ {G = ℤ/2} p

opaque
  normalS : (X : RP∞' ℓ-zero) → (fst X → E₁) → E₂
  normalS X f = subst (EM ℤ/2) (∑RP∞'const X 1) (S X (λ _ → 1) f)

  normalS-β : (X : RP∞' ℓ-zero) (f : fst X → E₁)
    → normalS X f ≡ subst (EM ℤ/2) (∑RP∞'const X 1) (S X (λ _ → 1) f)
  normalS-β X f = refl

opaque
  normalS-zero : (X : RP∞' ℓ-zero) (f : fst X → E₁)
    → UnordJoinR X (λ x → f x ≡ 0ₖ {G = ℤ/2} 1) → normalS X f ≡ 0ₖ {G = ℤ/2} 2
  normalS-zero X f w = normalS-β X f
    ∙ normalize-zero (∑RP∞' X (λ _ → 1)) (∑RP∞'const X 1)
        (S X (λ _ → 1) f) (rawS-zero X f w)

  normalS-loop-null :
    ((y : E₁) → cong (λ u → totalEM 1 u y)
      (emloop (RingStr.1r (snd ℤ/2Ring))) ≡ refl)
    → (y : E₁) → cong (λ u → normalS (EM₁-ℤ/2→RP∞' u) (λ _ → y))
      (emloop (RingStr.1r (snd ℤ/2Ring))) ≡ refl
  normalS-loop-null z y = G.homotopy-loop-null
    (λ u → normalS (EM₁-ℤ/2→RP∞' u) (λ _ → y)) (λ u → totalEM 1 u y)
    (funExt (λ u → normalS-β (EM₁-ℤ/2→RP∞' u) (λ _ → y)))
    (emloop (RingStr.1r (snd ℤ/2Ring))) (z y)

-- A constructor with the binary function and all its pointedness data
-- separate. On product points its computation is judgmental.
mkSmash : (f : E₁ → E₁ → E₂)
  (l : (b : E₁) → f (0ₖ {G = ℤ/2} 1) b ≡ 0ₖ {G = ℤ/2} 2)
  (r : (a : E₁) → f a (0ₖ {G = ℤ/2} 1) ≡ 0ₖ {G = ℤ/2} 2)
  → l (0ₖ {G = ℤ/2} 1) ≡ r (0ₖ {G = ℤ/2} 1) → C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2
fst (mkSmash f l r c) (inl _) = 0ₖ {G = ℤ/2} 2
fst (mkSmash f l r c) (inr (a , b)) = f (G.γ a) (G.γ b)
fst (mkSmash f l r c) (push (inl a) j) = r (G.γ a) (~ j)
fst (mkSmash f l r c) (push (inr b) j) = l (G.γ b) (~ j)
fst (mkSmash f l r c) (push (push _ k) j) = c (~ k) (~ j)
snd (mkSmash f l r c) = refl

X-loop : RP∞'∙ ℓ-zero ≡ RP∞'∙ ℓ-zero
X-loop t = EM₁-ℤ/2→RP∞' (emloop (RingStr.1r (snd ℤ/2Ring)) t)

frame-a frame-b : (t : I) → fst (X-loop t)
frame-a t = ua-gluePt notEquiv t true
frame-b t = ua-gluePt notEquiv t false

input : (t : I) → E₁ → E₁ → fst (X-loop t) → E₁
input t a b x = select b a (ua-ungluePathExt notEquiv t x)

input-constant : (t : I) (a : E₁) → input t a a ≡ (λ _ → a)
input-constant t a j x = select-constant a (ua-ungluePathExt notEquiv t x) j

wzero : (t : I) (x : fst (X-loop t)) → input t (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1) x ≡ 0ₖ {G = ℤ/2} 1
wzero t x j = input-constant t (0ₖ {G = ℤ/2} 1) j x

arm-a : (t : I)
  → Path (UnordJoinR (X-loop t) (λ x → input t (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1) x ≡ 0ₖ {G = ℤ/2} 1))
    (inlR (frame-a t , refl)) (inrR (wzero t))
arm-a t = pushR (frame-a t , refl) (wzero t) refl
arm-b : (t : I)
  → Path (UnordJoinR (X-loop t) (λ x → input t (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1) x ≡ 0ₖ {G = ℤ/2} 1))
    (inlR (frame-b t , refl)) (inrR (wzero t))
arm-b t = pushR (frame-b t , refl) (wzero t) refl

binary : (t : I) → E₁ → E₁ → E₂
binary t a b = normalS (X-loop t) (input t a b)

left : (t : I) (b : E₁) → binary t (0ₖ {G = ℤ/2} 1) b ≡ 0ₖ {G = ℤ/2} 2
left t b = normalS-zero (X-loop t) (input t (0ₖ {G = ℤ/2} 1) b)
  (inlR (frame-a t , refl))

right : (t : I) (a : E₁) → binary t a (0ₖ {G = ℤ/2} 1) ≡ 0ₖ {G = ℤ/2} 2
right t a = normalS-zero (X-loop t) (input t a (0ₖ {G = ℤ/2} 1))
  (inlR (frame-b t , refl))

both : (t : I) → left t (0ₖ {G = ℤ/2} 1) ≡ right t (0ₖ {G = ℤ/2} 1)
both t = cong (normalS-zero (X-loop t) (input t (0ₖ {G = ℤ/2} 1) (0ₖ {G = ℤ/2} 1)))
  (arm-a t ∙ sym (arm-b t))

M : (t : I) → C∙ ⋀∙ C∙ →∙ EM∙ ℤ/2 2
M t = mkSmash (binary t) (left t) (right t) (both t)
