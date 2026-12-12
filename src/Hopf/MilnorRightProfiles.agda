{-# OPTIONS --safe #-}
module Hopf.MilnorRightProfiles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.List.Properties using (++-assoc; length++)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; and-zeroʳ; ⊕-identityʳ; ⊕-assoc; ⊕-comm)
open import Hopf.MilnorDyadicTrajectories using (equal; parityCoefficient)
open import Hopf.MilnorAdmissibleTargets using (repeat)
open import Hopf.MilnorForwardCoefficients using
  (Advance; doneA; keepA; riseA; target; costA; sumAdvance; sumAdvance-cong;
   backward; runWord; listEqual; word-duality; backward-zero; forward-coefficient)
open import Hopf.MilnorDyadicFrobenius using (duplicate; no-zero)

-- A split at positive height c+1 replaces ξ_(c+1) by ξ_c².
-- Height zero denotes the unit; it has no split branch.
data RightStep : List ℕ → Type where
  doneR : RightStep []
  keepR : ∀ {cs} c → RightStep cs → RightStep (c ∷ cs)
  splitR : ∀ {cs} c → RightStep cs → RightStep (suc c ∷ cs)

profile : ∀ {cs} → RightStep cs → List ℕ
profile doneR = []
profile (keepR c s) = c ∷ profile s
profile (splitR c s) = c ∷ c ∷ profile s

count : ∀ {cs} → RightStep cs → ℕ
count doneR = 0
count (keepR c s) = count s
count (splitR c s) = suc (count s)

sumRight : ∀ cs → (RightStep cs → Bool) → Bool
sumRight [] f = f doneR
sumRight (zero ∷ cs) f = sumRight cs (λ s → f (keepR 0 s))
sumRight (suc c ∷ cs) f = sumRight cs (λ s → f (keepR (suc c) s)) ⊕ sumRight cs (λ s → f (splitR c s))

right-cong : ∀ cs f g → (∀ s → f s ≡ g s) → sumRight cs f ≡ sumRight cs g
right-cong [] f g same = same doneR
right-cong (zero ∷ cs) f g same = right-cong cs _ _ (λ s → same (keepR 0 s))
right-cong (suc c ∷ cs) f g same = cong₂ _⊕_
  (right-cong cs _ _ (λ s → same (keepR (suc c) s)))
  (right-cong cs _ _ (λ s → same (splitR c s)))

right-zero : ∀ cs f → (∀ s → f s ≡ false) → sumRight cs f ≡ false
right-zero [] f gone = gone doneR
right-zero (zero ∷ cs) f gone = right-zero cs _ (λ s → gone (keepR 0 s))
right-zero (suc c ∷ cs) f gone = cong₂ _⊕_
  (right-zero cs _ (λ s → gone (keepR (suc c) s)))
  (right-zero cs _ (λ s → gone (splitR c s)))

private
  xor-switch : ∀ a b c → a ⊕ (b ⊕ c) ≡ b ⊕ (a ⊕ c)
  xor-switch a b c = ⊕-assoc a b c ∙ cong (_⊕ c) (⊕-comm a b) ∙ sym (⊕-assoc b a c)
  xor-shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  xor-shuffle a b c d = sym (⊕-assoc a b (c ⊕ d)) ∙ cong (a ⊕_) (xor-switch b c d) ∙ ⊕-assoc a c (b ⊕ d)

right-add : ∀ cs f g → sumRight cs (λ s → f s ⊕ g s) ≡ sumRight cs f ⊕ sumRight cs g
right-add [] f g = refl
right-add (zero ∷ cs) f g = right-add cs (λ s → f (keepR 0 s)) (λ s → g (keepR 0 s))
right-add (suc c ∷ cs) f g = cong₂ _⊕_
  (right-add cs (λ s → f (keepR (suc c) s)) (λ s → g (keepR (suc c) s)))
  (right-add cs (λ s → f (splitR c s)) (λ s → g (splitR c s)))
  ∙ xor-shuffle
    (sumRight cs (λ s → f (keepR (suc c) s))) (sumRight cs (λ s → g (keepR (suc c) s)))
    (sumRight cs (λ s → f (splitR c s))) (sumRight cs (λ s → g (splitR c s)))

private
  masks : ℕ → (ℕ → List ℕ → Bool) → Bool
  masks zero f = f 0 []
  masks (suc n) f = masks n (λ k cs → f k (0 ∷ cs)) ⊕ masks n (λ k cs → f (suc k) (1 ∷ cs))

  masks-cong : ∀ n f g → (∀ k cs → f k cs ≡ g k cs) → masks n f ≡ masks n g
  masks-cong zero f g same = same 0 []
  masks-cong (suc n) f g same = cong₂ _⊕_
    (masks-cong n _ _ (λ k cs → same k (0 ∷ cs)))
    (masks-cong n _ _ (λ k cs → same (suc k) (1 ∷ cs)))

  masks-zero : ∀ n f → (∀ k cs → f k cs ≡ false) → masks n f ≡ false
  masks-zero zero f gone = gone 0 []
  masks-zero (suc n) f gone = cong₂ _⊕_
    (masks-zero n _ (λ k cs → gone k (0 ∷ cs)))
    (masks-zero n _ (λ k cs → gone (suc k) (1 ∷ cs)))

  advance-masks : ∀ n f → sumAdvance (repeat n 0) (λ s → f (costA s) (target s)) ≡ masks n f
  advance-masks zero f = refl
  advance-masks (suc n) f = cong₂ _⊕_
    (advance-masks n (λ k cs → f k (0 ∷ cs)))
    (advance-masks n (λ k cs → f (suc k) (1 ∷ cs)))

  append-length : ∀ (ps qs : List ℕ) → length ps ≡ length qs → ∀ (us vs : List ℕ) → length us ≡ length vs
    → length (ps ++ us) ≡ length (qs ++ vs)
  append-length ps qs same us vs same′ = length++ ps us ∙ cong₂ _+_ same same′ ∙ sym (length++ qs vs)

  expand : ∀ w ps qs → length ps ≡ length qs → ∀ cs (test : ℕ → Bool)
    → masks (length cs) (λ k ds → test k and backward w (ps ++ ds) (qs ++ cs))
      ≡ sumRight cs (λ s → test (count s) and
          backward w (ps ++ repeat (length (profile s)) 0) (qs ++ profile s))
  expand w ps qs len [] test = refl
  expand w ps qs len (zero ∷ cs) test = cong₂ _⊕_ (keep 0)
    (masks-zero (length cs) _ λ k ds → cong (test (suc k) and_) (no-zero w ps qs len 0 ds cs)
      ∙ and-zeroʳ (test (suc k)))
    ∙ ⊕-identityʳ _
    where
    keep : ∀ c → masks (length cs) (λ k ds → test k and backward w (ps ++ 0 ∷ ds) (qs ++ c ∷ cs))
      ≡ sumRight cs (λ s → test (count s) and
          backward w (ps ++ 0 ∷ repeat (length (profile s)) 0) (qs ++ c ∷ profile s))
    keep c = masks-cong (length cs) _ _ (λ k ds → cong (test k and_) (cong₂ (backward w)
        (sym (++-assoc ps (0 ∷ []) ds)) (sym (++-assoc qs (c ∷ []) cs))))
      ∙ expand w (ps ++ 0 ∷ []) (qs ++ c ∷ []) (append-length ps qs len (0 ∷ []) (c ∷ []) refl) cs test
      ∙ right-cong cs _ _ (λ s → cong (test (count s) and_) (cong₂ (backward w)
        (++-assoc ps (0 ∷ []) (repeat (length (profile s)) 0)) (++-assoc qs (c ∷ []) (profile s))))
  expand w ps qs len (suc c ∷ cs) test = cong₂ _⊕_ keep split
    where
    keep : masks (length cs) (λ k ds → test k and backward w (ps ++ 0 ∷ ds) (qs ++ suc c ∷ cs))
      ≡ sumRight cs (λ s → test (count s) and
          backward w (ps ++ 0 ∷ repeat (length (profile s)) 0) (qs ++ suc c ∷ profile s))
    keep = masks-cong (length cs) _ _ (λ k ds → cong (test k and_) (cong₂ (backward w)
        (sym (++-assoc ps (0 ∷ []) ds)) (sym (++-assoc qs (suc c ∷ []) cs))))
      ∙ expand w (ps ++ 0 ∷ []) (qs ++ suc c ∷ []) (append-length ps qs len (0 ∷ []) (suc c ∷ []) refl) cs test
      ∙ right-cong cs _ _ (λ s → cong (test (count s) and_) (cong₂ (backward w)
        (++-assoc ps (0 ∷ []) (repeat (length (profile s)) 0)) (++-assoc qs (suc c ∷ []) (profile s))))

    split : masks (length cs) (λ k ds → test (suc k) and backward w (ps ++ 1 ∷ ds) (qs ++ suc c ∷ cs))
      ≡ sumRight cs (λ s → test (suc (count s)) and
          backward w (ps ++ 0 ∷ 0 ∷ repeat (length (profile s)) 0) (qs ++ c ∷ c ∷ profile s))
    split = masks-cong (length cs) _ _ (λ k ds → cong (test (suc k) and_)
        (sym (duplicate w ps qs len 0 ds c cs) ∙ cong₂ (backward w)
          (sym (++-assoc ps (0 ∷ 0 ∷ []) ds)) (sym (++-assoc qs (c ∷ c ∷ []) cs))))
      ∙ expand w (ps ++ 0 ∷ 0 ∷ []) (qs ++ c ∷ c ∷ [])
        (append-length ps qs len (0 ∷ 0 ∷ []) (c ∷ c ∷ []) refl) cs (λ k → test (suc k))
      ∙ right-cong cs _ _ (λ s → cong (test (suc (count s)) and_) (cong₂ (backward w)
        (++-assoc ps (0 ∷ 0 ∷ []) (repeat (length (profile s)) 0)) (++-assoc qs (c ∷ c ∷ []) (profile s))))

runWord-append : ∀ w v cs f → runWord (w ++ v) cs f ≡ runWord v cs (λ ds → runWord w ds f)
runWord-append [] v cs f = refl
runWord-append (a ∷ w) v cs f = runWord-append w v cs
  (λ ds → sumAdvance ds (λ s → equal a (costA s) and f (target s)))

-- The coefficient of right Sq^r is exactly the coefficient of T^r
-- in the multiplicative substitution ξ_c ↦ ξ_c+ξ_(c−1)²T.
right-formula : ∀ w r cs → parityCoefficient (w ++ r ∷ []) cs
  ≡ sumRight cs (λ s → equal r (count s) and parityCoefficient w (profile s))
right-formula w r cs = sym (forward-coefficient (w ++ r ∷ []) cs)
  ∙ runWord-append w (r ∷ []) (repeat (length cs) 0) (λ ds → listEqual ds cs)
  ∙ sumAdvance-cong (repeat (length cs) 0) _ _ (λ s → cong (equal r (costA s) and_)
      (word-duality w (target s) cs))
  ∙ advance-masks (length cs) (λ k ds → equal r k and backward w ds cs)
  ∙ expand w [] [] refl cs (equal r)
  ∙ right-cong cs _ _ (λ s → cong (equal r (count s) and_) (backward-zero w (profile s)))
