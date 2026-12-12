{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileSums where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)

equal : ∀ {N} → Fin N → Fin N → Bool
equal fz fz = true
equal fz (fs j) = false
equal (fs i) fz = false
equal (fs i) (fs j) = equal i j

private variable ℓ : Level

module At (R : CommRing ℓ) where
  A = fst R
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0RightAnnihilates)

  sum : ∀ N → (Fin N → A) → A
  sum zero f = 0r
  sum (suc N) f = f fz + sum N (λ i → f (fs i))

  pick : Bool → A → A
  pick false a = 0r
  pick true a = a

  congruent : ∀ N f g → (∀ i → f i ≡ g i) → sum N f ≡ sum N g
  congruent zero f g e = refl
  congruent (suc N) f g e = cong₂ _+_ (e fz) (congruent N _ _ (λ i → e (fs i)))

  zeros : ∀ N → sum N (λ _ → 0r) ≡ 0r
  zeros zero = refl
  zeros (suc N) = cong (0r +_) (zeros N) ∙ +IdL 0r

  all-zero : ∀ N f → (∀ i → f i ≡ 0r) → sum N f ≡ 0r
  all-zero N f e = congruent N f (λ _ → 0r) e ∙ zeros N

  private
    shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    shuffle a b c d = sym (+Assoc a b (c + d)) ∙ cong (a +_)
      (+Assoc b c d ∙ cong (_+ d) (+Comm b c) ∙ sym (+Assoc c b d)) ∙ +Assoc a c (b + d)

  add : ∀ N f g → sum N (λ i → f i + g i) ≡ sum N f + sum N g
  add zero f g = sym (+IdL 0r)
  add (suc N) f g = cong (f fz + g fz +_) (add N (λ i → f (fs i)) (λ i → g (fs i)))
    ∙ shuffle (f fz) (g fz) (sum N (λ i → f (fs i))) (sum N (λ i → g (fs i)))

  multiply : ∀ N x f → x · sum N f ≡ sum N (λ i → x · f i)
  multiply zero x f = 0RightAnnihilates x
  multiply (suc N) x f = ·DistR+ x (f fz) (sum N (λ i → f (fs i)))
    ∙ cong (x · f fz +_) (multiply N x (λ i → f (fs i)))

  delta : ∀ {N} (weights : Fin N → A) k
    → sum N (λ i → weights i · pick (equal i k) 1r) ≡ weights k
  delta {suc N} weights fz = cong₂ _+_ (·IdR (weights fz))
    (all-zero N _ (λ i → 0RightAnnihilates (weights (fs i)))) ∙ +IdR (weights fz)
  delta {suc N} weights (fs k) = cong₂ _+_ (0RightAnnihilates (weights fz))
    (delta (λ i → weights (fs i)) k) ∙ +IdL (weights (fs k))

  hom-pick-one : (g : CommRingHom R R) → ∀ b → fst g (pick b 1r) ≡ pick b 1r
  hom-pick-one g false = IsCommRingHom.pres0 (snd g)
  hom-pick-one g true = IsCommRingHom.pres1 (snd g)

  image-delta : (g : CommRingHom R R) → ∀ {N} (weights : Fin N → A) k
    → sum N (λ i → weights i · fst g (pick (equal i k) 1r)) ≡ weights k
  image-delta g {N} weights k = congruent N _ _
    (λ i → cong (weights i ·_) (hom-pick-one g (equal i k))) ∙ delta weights k
