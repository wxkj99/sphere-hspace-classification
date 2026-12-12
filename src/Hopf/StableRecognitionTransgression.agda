{-# OPTIONS --safe #-}
module Hopf.StableRecognitionTransgression where

-- The index bijection in (A.18)--(A.21), independent of a spectral
-- sequence. This identifies the *words* transgressing in the induction;
-- it does not identify a power at the base with a power in the fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; _∸_; +∸; +-zero; +-assoc; +-comm; ·-identityˡ; ·-distribʳ)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as ⊥
open import Hopf.StableRecognitionIndices
open import Hopf.Dimensions using (pow2)

private
  -- The Nat subtraction defining excess is genuine (no truncation loss).
  tail<head : ∀ a w → Admissible (a ∷ w) → Weight w < a
  tail<head a [] ad = ad
  tail<head a (b ∷ w) (ab , aw) = <≤-trans (<-+ˡ (tail<head b w aw)) ab

excess-positive : ∀ a w → Admissible (a ∷ w) → 0 < excess (a ∷ w)
excess-positive a w ad = ≤-+-cancelʳ {k = Weight w} (subst (suc (Weight w) ≤_)
  (sym (≤-∸-+-cancel (<-weaken (tail<head a w ad)))) (tail<head a w ad))

module Successor (n : ℕ) (pos : 0 < n) where
  step : List ℕ → List ℕ
  step w = (n + Weight w) ∷ w

  Jword : ℕ → List ℕ → List ℕ
  Jword zero w = w
  Jword (suc s) w = step (Jword s w)

  step-excess : ∀ w → excess (step w) ≡ n
  step-excess w = +∸ n (Weight w)

  doubled : ∀ w → n + Weight (step w) ≡ (n + Weight w) + (n + Weight w)
  doubled w = cong (n +_) (+-comm (n + Weight w) (Weight w)) ∙ +-assoc n (Weight w) (n + Weight w)

  transgression-degree : ∀ s w → n + Weight (Jword s w) ≡ pow2 s · (n + Weight w)
  transgression-degree zero w = sym (·-identityˡ _)
  transgression-degree (suc s) w = doubled (Jword s w) ∙ cong₂ _+_ (transgression-degree s w) (transgression-degree s w)
    ∙ ·-distribʳ (pow2 s) (pow2 s) (n + Weight w)

  private
    solve-head : ∀ a w → Admissible (a ∷ w) → a ≡ excess (a ∷ w) + Weight w
    solve-head a w ad = sym (≤-∸-+-cancel (<-weaken (tail<head a w ad)))
    step-adm : ∀ w → Admissible w → excess w ≤ n → Admissible (step w)
    step-adm [] ad e = subst (0 <_) (sym (+-zero n)) pos
    step-adm (a ∷ w) ad e = ≤-trans (≤-+ˡ {k = a} (subst (_≤ n + Weight w) (sym (solve-head a w ad)) (≤-+ʳ e)))
      (≤-reflexive (+-assoc a n (Weight w) ∙ cong (_+ Weight w) (+-comm a n) ∙ sym (+-assoc n a (Weight w)))) , ad

  include : Gen n → Gen (suc n)
  include (w , ad , e) = w , ad , ≤-suc e
  liftGen : Gen (suc n) → Gen (suc n)
  liftGen (w , ad , e) = step w , step-adm w ad (pred-≤-pred e) , subst (_< suc n) (sym (step-excess w)) <-suc

  forward : (ℕ × Gen n) → Gen (suc n)
  forward (zero , x) = include x
  forward (suc s , x) = liftGen (forward (s , x))

  word-β : ∀ s x → forward (s , x) .fst ≡ Jword s (x .fst)
  word-β zero x = refl
  word-β (suc s) x = cong step (word-β s x)

  private
    ext : ∀ {k} {x y : Gen k} → x .fst ≡ y .fst → x ≡ y
    ext = Σ≡Prop (λ w → isProp× (admissibleProp w) isProp≤)

    strip : ∀ a w → (ad : Admissible (a ∷ w)) → excess (a ∷ w) ≡ n
          → Σ[ y ∈ Gen (suc n) ] (step (y .fst) ≡ a ∷ w)
    strip a [] ad eq = ([] , tt , ≤-suc pos) , cong (_∷ []) (sym (cong (_+ 0) eq) ∙ sym (solve-head a [] ad))
    strip a (b ∷ w) ad eq = ((b ∷ w) , ad .snd , suc-≤-suc bound) , cong (_∷ b ∷ w) (sym headEq)
      where
      headEq = solve-head a (b ∷ w) ad ∙ cong (_+ Weight (b ∷ w)) eq
      bound : excess (b ∷ w) ≤ n
      bound = ≤-+-cancelʳ {k = Weight w} (subst (_≤ n + Weight w) (solve-head b w (ad .snd))
        (≤-+-cancelˡ {k = b} (subst (b + b ≤_)
          (headEq ∙ +-assoc n b (Weight w) ∙ cong (_+ Weight w) (+-comm n b) ∙ sym (+-assoc b n (Weight w))) (ad .fst))))

    -- Structural descent on the tail; the proof of admissibility is
    -- reconstructed at each stage, never a decidable choice of a Sq map.
    peel : (w : List ℕ) (ad : Admissible w) (e : excess w < suc n)
         → Σ[ z ∈ (ℕ × Gen n) ] (forward z .fst ≡ w)
    peel [] ad e = (0 , [] , ad , pos) , refl
    peel (a ∷ w) ad e with ≤-split (pred-≤-pred e)
    ... | inl low = (0 , (a ∷ w) , ad , low) , refl
    ... | inr eq = (suc (z .fst) , z .snd) , (cong step ih ∙ h)
      where
      adw : Admissible w
      adw = rest a w ad
        where
        rest : ∀ a w → Admissible (a ∷ w) → Admissible w
        rest a [] _ = tt
        rest a (b ∷ w) h = h .snd
      sy = strip a w ad eq
      tailW : List ℕ → List ℕ
      tailW [] = []
      tailW (x ∷ xs) = xs
      wEq = cong tailW (sy .snd)
      h = cong step (sym wEq) ∙ sy .snd
      result = peel w adw (subst (λ v → excess v < suc n) wEq (sy .fst .snd .snd))
      z = result .fst
      ih = result .snd

    inject : ∀ s t x y → forward (s , x) .fst ≡ forward (t , y) .fst → (s , x) ≡ (t , y)
    inject zero zero x y p i = 0 , ext {k = n} {x = x} {y = y} p i
    inject zero (suc t) x y p = ⊥.rec (<-irrefl (subst (_< n) (cong excess p ∙ step-excess (forward (t , y) .fst)) (x .snd .snd)))
    inject (suc s) zero x y p = ⊥.rec (<-irrefl (subst (_< n) (cong excess (sym p) ∙ step-excess (forward (s , x) .fst)) (y .snd .snd)))
    inject (suc s) (suc t) x y p = cong (λ z → suc (z .fst) , z .snd) (inject s t x y (cong drop p))
      where
      drop : List ℕ → List ℕ
      drop [] = []
      drop (x ∷ xs) = xs

  J-index-iso : Iso (ℕ × Gen n) (Gen (suc n))
  Iso.fun J-index-iso = forward
  Iso.inv J-index-iso (w , ad , e) = peel w ad e .fst
  Iso.sec J-index-iso (w , ad , e) = ext (peel w ad e .snd)
  Iso.ret J-index-iso (s , x) = inject _ s _ x (peel _ _ _ .snd)
