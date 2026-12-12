{-# OPTIONS --safe #-}
module Hopf.MilnorForwardCoefficients where

open import Cubical.Foundations.Prelude hiding (_◁_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; injSuc; discreteℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; ⊕-identityʳ; ⊕-assoc; ⊕-comm; and-zeroʳ)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2)
open import Hopf.MilnorDyadicTrajectories using
  (Step; done; _◁_; keep; down; source; cost; sumSteps; sumSteps-cong; sumSteps-zero;
   equal; equal-hit; equal-miss; allZero; parityCoefficient)
open import Hopf.MilnorAdmissibleTargets using (repeat)
open import Hopf.MilnorDyadicDegrees using (source-length)

data Advance : List ℕ → Type where
  doneA : Advance []
  keepA : ∀ {cs} c → Advance cs → Advance (c ∷ cs)
  riseA : ∀ {cs} c → Advance cs → Advance (c ∷ cs)

target : ∀ {cs} → Advance cs → List ℕ
target doneA = []
target (keepA c s) = c ∷ target s
target (riseA c s) = suc c ∷ target s

costA : ∀ {cs} → Advance cs → ℕ
costA doneA = 0
costA (keepA c s) = costA s
costA (riseA c s) = pow2 c + costA s

sumAdvance : ∀ cs → (Advance cs → Bool) → Bool
sumAdvance [] f = f doneA
sumAdvance (c ∷ cs) f = sumAdvance cs (λ s → f (keepA c s)) ⊕ sumAdvance cs (λ s → f (riseA c s))

listEqual : List ℕ → List ℕ → Bool
listEqual [] [] = true
listEqual [] (_ ∷ _) = false
listEqual (_ ∷ _) [] = false
listEqual (a ∷ as) (b ∷ bs) = equal a b and listEqual as bs

sumAdvance-cong : ∀ cs (f g : Advance cs → Bool) → (∀ s → f s ≡ g s)
  → sumAdvance cs f ≡ sumAdvance cs g
sumAdvance-cong [] f g p = p doneA
sumAdvance-cong (c ∷ cs) f g p = cong₂ _⊕_
  (sumAdvance-cong cs _ _ (λ s → p (keepA c s))) (sumAdvance-cong cs _ _ (λ s → p (riseA c s)))

sumAdvance-zero : ∀ cs (f : Advance cs → Bool) → (∀ s → f s ≡ false) → sumAdvance cs f ≡ false
sumAdvance-zero [] f p = p doneA
sumAdvance-zero (c ∷ cs) f p = cong₂ _⊕_
  (sumAdvance-zero cs _ (λ s → p (keepA c s))) (sumAdvance-zero cs _ (λ s → p (riseA c s)))

private
  switch : ∀ a b c → a and (b and c) ≡ b and (a and c)
  switch a false c = and-zeroʳ a
  switch a true c = refl
  distribute : ∀ a b c → a and (b ⊕ c) ≡ (a and b) ⊕ (a and c)
  distribute false b c = refl
  distribute true b c = refl
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = sym (⊕-assoc a b (c ⊕ d)) ∙ cong (a ⊕_)
    (⊕-assoc b c d ∙ cong (_⊕ d) (⊕-comm b c) ∙ sym (⊕-assoc c b d)) ∙ ⊕-assoc a c (b ⊕ d)

sumAdvance-add : ∀ cs (f g : Advance cs → Bool)
  → sumAdvance cs (λ s → f s ⊕ g s) ≡ sumAdvance cs f ⊕ sumAdvance cs g
sumAdvance-add [] f g = refl
sumAdvance-add (c ∷ cs) f g = cong₂ _⊕_
  (sumAdvance-add cs (λ s → f (keepA c s)) (λ s → g (keepA c s)))
  (sumAdvance-add cs (λ s → f (riseA c s)) (λ s → g (riseA c s)))
  ∙ shuffle (sumAdvance cs (λ s → f (keepA c s))) (sumAdvance cs (λ s → g (keepA c s)))
    (sumAdvance cs (λ s → f (riseA c s))) (sumAdvance cs (λ s → g (riseA c s)))

sumAdvance-scalar : ∀ cs b (f : Advance cs → Bool)
  → sumAdvance cs (λ s → b and f s) ≡ b and sumAdvance cs f
sumAdvance-scalar cs false f = sumAdvance-zero cs _ (λ _ → refl)
sumAdvance-scalar cs true f = refl

sumSteps-scalar : ∀ cs b (f : Step cs → Bool)
  → sumSteps cs (λ s → b and f s) ≡ b and sumSteps cs f
sumSteps-scalar cs false f = sumSteps-zero cs _ (λ _ → refl)
sumSteps-scalar cs true f = refl

row : (ℕ → Bool) → List ℕ → List ℕ → Bool
row f cs ds = sumAdvance cs (λ s → f (costA s) and listEqual (target s) ds)

column : (ℕ → Bool) → List ℕ → List ℕ → Bool
column f ds cs = sumSteps ds (λ s → f (cost s) and listEqual cs (source s))

private
  row-cons : ∀ f c cs d ds → row f (c ∷ cs) (d ∷ ds)
    ≡ (equal c d and row f cs ds) ⊕ (equal (suc c) d and row (λ n → f (pow2 c + n)) cs ds)
  row-cons f c cs d ds = cong₂ _⊕_
    (sumAdvance-cong cs _ _ (λ s → switch (f (costA s)) (equal c d) (listEqual (target s) ds))
      ∙ sumAdvance-scalar cs (equal c d) _)
    (sumAdvance-cong cs _ _ (λ s → switch (f (pow2 c + costA s)) (equal (suc c) d) (listEqual (target s) ds))
      ∙ sumAdvance-scalar cs (equal (suc c) d) _)

  column-zero : ∀ f cs → column f (0 ∷ cs) [] ≡ false
  column-zero f cs = sumSteps-zero cs _ (λ s → and-zeroʳ (f (cost s)))
  column-suc : ∀ f d ds → column f (suc d ∷ ds) [] ≡ false
  column-suc f d ds = cong₂ _⊕_
    (sumSteps-zero ds _ (λ s → and-zeroʳ (f (cost s))))
    (sumSteps-zero ds _ (λ s → and-zeroʳ (f (pow2 d + cost s))))
  row-nil : ∀ f c cs → row f (c ∷ cs) [] ≡ false
  row-nil f c cs = sumAdvance-zero (c ∷ cs) _ gone
    where
    gone : ∀ s → f (costA s) and listEqual (target s) [] ≡ false
    gone (keepA c s) = and-zeroʳ (f (costA s))
    gone (riseA c s) = and-zeroʳ (f (pow2 c + costA s))

  col-zero-cons : ∀ f c cs ds → column f (0 ∷ ds) (c ∷ cs) ≡ equal c 0 and column f ds cs
  col-zero-cons f c cs ds = sumSteps-cong ds _ _ (λ s → switch (f (cost s)) (equal c 0) (listEqual cs (source s)))
    ∙ sumSteps-scalar ds (equal c 0) _
  col-suc-cons : ∀ f c cs d ds → column f (suc d ∷ ds) (c ∷ cs)
    ≡ (equal c (suc d) and column f ds cs) ⊕ (equal c d and column (λ n → f (pow2 d + n)) ds cs)
  col-suc-cons f c cs d ds = cong₂ _⊕_
    (sumSteps-cong ds _ _ (λ s → switch (f (cost s)) (equal c (suc d)) (listEqual cs (source s)))
      ∙ sumSteps-scalar ds (equal c (suc d)) _)
    (sumSteps-cong ds _ _ (λ s → switch (f (pow2 d + cost s)) (equal c d) (listEqual cs (source s)))
      ∙ sumSteps-scalar ds (equal c d) _)

  equal-suc : ∀ c d → equal (suc c) (suc d) ≡ equal c d
  equal-suc c d with discreteℕ c d | discreteℕ (suc c) (suc d)
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes p | no absent = E.rec (absent (cong suc p))
  ... | no absent | yes p = E.rec (absent (injSuc p))

  equal-select : ∀ c d (f : ℕ → Bool) → equal c d and f c ≡ equal c d and f d
  equal-select c d f = choose (discreteℕ c d)
    where
    choose : Dec (c ≡ d) → equal c d and f c ≡ equal c d and f d
    choose (yes p) = cong (λ e → equal c d and f e) p
    choose (no apart) = cong (_and f c) (equal-miss c d apart)
      ∙ sym (cong (_and f d) (equal-miss c d apart))

-- Transposition of the finite dyadic Cartan matrix, with any test on cost.
step-duality : ∀ f cs ds → row f cs ds ≡ column f ds cs
step-duality f [] [] = refl
step-duality f [] (zero ∷ ds) = and-zeroʳ (f 0) ∙ sym (column-zero f ds)
step-duality f [] (suc d ∷ ds) = and-zeroʳ (f 0) ∙ sym (column-suc f d ds)
step-duality f (c ∷ cs) [] = row-nil f c cs ∙ sym (and-zeroʳ (f 0))
step-duality f (c ∷ cs) (zero ∷ ds) = row-cons f c cs 0 ds
  ∙ cong₂ _⊕_ (cong (equal c 0 and_) (step-duality f cs ds)) refl
  ∙ ⊕-identityʳ _ ∙ sym (col-zero-cons f c cs ds)
step-duality f (c ∷ cs) (suc d ∷ ds) = row-cons f c cs (suc d) ds
  ∙ cong₂ _⊕_ (cong (equal c (suc d) and_) (step-duality f cs ds))
    (cong₂ _and_ (equal-suc c d) (step-duality (λ n → f (pow2 c + n)) cs ds)
      ∙ equal-select c d (λ e → column (λ n → f (pow2 e + n)) ds cs))
  ∙ sym (col-suc-cons f c cs d ds)

runWord : List ℕ → List ℕ → (List ℕ → Bool) → Bool
runWord [] cs k = k cs
runWord (a ∷ w) cs k = runWord w cs
  (λ ds → sumAdvance ds (λ s → equal a (costA s) and k (target s)))

runWord-zero : ∀ w cs → runWord w cs (λ _ → false) ≡ false
runWord-zero [] cs = refl
runWord-zero (a ∷ w) cs = cong (runWord w cs)
  (funExt λ ds → sumAdvance-zero ds _ (λ s → and-zeroʳ (equal a (costA s)))) ∙ runWord-zero w cs

runWord-add : ∀ w cs (f g : List ℕ → Bool)
  → runWord w cs (λ ds → f ds ⊕ g ds) ≡ runWord w cs f ⊕ runWord w cs g
runWord-add [] cs f g = refl
runWord-add (a ∷ w) cs f g = cong (runWord w cs) (funExt λ ds →
  sumAdvance-cong ds _ _ (λ s → distribute (equal a (costA s)) (f (target s)) (g (target s)))
    ∙ sumAdvance-add ds _ _) ∙ runWord-add w cs _ _

runWord-scalar : ∀ w cs b (f : List ℕ → Bool)
  → runWord w cs (λ ds → b and f ds) ≡ b and runWord w cs f
runWord-scalar w cs false f = runWord-zero w cs
runWord-scalar w cs true f = refl

runWord-steps : ∀ w cs ds (f : Step ds → List ℕ → Bool)
  → runWord w cs (λ es → sumSteps ds (λ s → f s es)) ≡ sumSteps ds (λ s → runWord w cs (f s))
runWord-steps w cs [] f = refl
runWord-steps w cs (zero ∷ ds) f = runWord-steps w cs ds (λ s → f (keep 0 ◁ s))
runWord-steps w cs (suc d ∷ ds) f = runWord-add w cs _ _
  ∙ cong₂ _⊕_ (runWord-steps w cs ds (λ s → f (keep (suc d) ◁ s)))
    (runWord-steps w cs ds (λ s → f (down d ◁ s)))

backward : List ℕ → List ℕ → List ℕ → Bool
backward [] cs ds = listEqual cs ds
backward (a ∷ w) cs ds = sumSteps ds (λ s → equal a (cost s) and backward w cs (source s))

word-duality : ∀ w cs ds → runWord w cs (λ es → listEqual es ds) ≡ backward w cs ds
word-duality [] cs ds = refl
word-duality (a ∷ w) cs ds = cong (runWord w cs) (funExt λ es → step-duality (equal a) es ds)
  ∙ runWord-steps w cs ds (λ s es → equal a (cost s) and listEqual es (source s))
  ∙ sumSteps-cong ds _ _ (λ s → runWord-scalar w cs (equal a (cost s)) (λ es → listEqual es (source s))
    ∙ cong (equal a (cost s) and_) (word-duality w cs (source s)))

private
  zero-match : ∀ cs → listEqual (repeat (length cs) 0) cs ≡ allZero cs
  zero-match [] = refl
  zero-match (zero ∷ cs) = zero-match cs
  zero-match (suc c ∷ cs) = refl

backward-zero : ∀ w ds → backward w (repeat (length ds) 0) ds ≡ parityCoefficient w ds
backward-zero [] ds = zero-match ds
backward-zero (a ∷ w) ds = sumSteps-cong ds _ _ λ s → cong (equal a (cost s) and_)
  (cong (λ cs → backward w cs (source s)) (cong (λ n → repeat n 0) (sym (source-length s)))
    ∙ backward-zero w (source s))

-- The actual geometric proof only needs the forward finite expansion.
-- All reordering of its paths into inverse target coefficients is here.
forward-coefficient : ∀ w ds
  → runWord w (repeat (length ds) 0) (λ es → listEqual es ds) ≡ parityCoefficient w ds
forward-coefficient w ds = word-duality w (repeat (length ds) 0) ds ∙ backward-zero w ds
