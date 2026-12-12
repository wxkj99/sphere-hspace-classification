{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelGrading where

-- Bigrading of the already constructed finite differential and
-- contraction.  A due factor has |X|=(0,t), |Y|=(t+1,0).
-- Every summand of the actual d has shift (t+1,-t); every summand of h
-- has the opposite shift.  Units inserted in deleted factors have
-- bidegree (0,0).

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-assoc; +-comm)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelFinite
open import Hopf.StableRecognitionBorelSubbasis using (All)

data Label : Type where
  keep : ℕ → Label
  due : Label

Labels : Type
Labels = List Label

mark : Label → Bool
mark (keep w) = false
mark due = true

marks : Labels → Shape
marks [] = []
marks (l ∷ ls) = mark l ∷ marks ls

private
  all-map : {A B : Type} (f : A → B) {P : A → Type} {R : B → Type}
    → (∀ a → P a → R (f a)) → (xs : List A) → All P xs → All R (map f xs)
  all-map f h [] all = tt
  all-map f h (x ∷ xs) all = h x (fst all) , all-map f h xs (snd all)

  row-list : {A B : Type} (b : B) (xs : List A)
    → run (row b) Q.[ xs ] ≡ Q.[ map (b ,_) xs ]
  row-list b [] = zero-law (row b)
  row-list b (x ∷ xs) = add-law (row b) (single x) Q.[ xs ]
    ∙ cong₂ _⊕_ (row-single b x) (row-list b xs)

  rotate : ∀ a b c → (a + b) + c ≡ (b + c) + a
  rotate a b c = sym (+-assoc a b c) ∙ +-comm a (b + c)

module At (t : ℕ) where
  weight : Label → ℕ
  weight (keep w) = w
  weight due = t

  factor-p : ℕ → Basis → ℕ
  factor-p w (power j) = j · suc w
  factor-p w (mixed j) = j · suc w

  factor-q : ℕ → Basis → ℕ
  factor-q w (power j) = zero
  factor-q w (mixed j) = w

  p : (ls : Labels) → Input (marks ls) → ℕ
  p [] x = zero
  p (l ∷ ls) (b , x) = factor-p (weight l) b + p ls x

  q : (ls : Labels) → Input (marks ls) → ℕ
  q [] x = zero
  q (l ∷ ls) (b , x) = factor-q (weight l) b + q ls x

  out-p : (ls : Labels) → Output (marks ls) → ℕ
  out-p [] x = zero
  out-p (keep w ∷ ls) (b , x) = factor-p w b + out-p ls x
  out-p (due ∷ ls) x = out-p ls x

  out-q : (ls : Labels) → Output (marks ls) → ℕ
  out-q [] x = zero
  out-q (keep w ∷ ls) (b , x) = factor-q w b + out-q ls x
  out-q (due ∷ ls) x = out-q ls x

  Up : (ls : Labels) → Input (marks ls) → Input (marks ls) → Type
  Up ls x y = (p ls y ≡ p ls x + suc t) × (q ls x ≡ q ls y + t)

  d-terms : (ls : Labels) → Input (marks ls) → List (Input (marks ls))
  d-terms [] x = []
  d-terms (keep w ∷ ls) (b , x) = map (b ,_) (d-terms ls x)
  d-terms (due ∷ ls) (power j , x) = map (power j ,_) (d-terms ls x)
  d-terms (due ∷ ls) (mixed j , x) = (power (suc j) , x) ∷ map (mixed j ,_) (d-terms ls x)

  h-terms : (ls : Labels) → Input (marks ls) → List (Input (marks ls))
  h-terms [] x = []
  h-terms (keep w ∷ ls) (b , x) = map (b ,_) (h-terms ls x)
  h-terms (due ∷ ls) (power zero , x) = map (power zero ,_) (h-terms ls x)
  h-terms (due ∷ ls) (power (suc j) , x) = (mixed j , x) ∷ []
  h-terms (due ∷ ls) (mixed j , x) = []

  delete-terms : (ls : Labels) → Input (marks ls) → List (Output (marks ls))
  delete-terms [] x = x ∷ []
  delete-terms (keep w ∷ ls) (b , x) = map (b ,_) (delete-terms ls x)
  delete-terms (due ∷ ls) (power zero , x) = delete-terms ls x
  delete-terms (due ∷ ls) (power (suc j) , x) = []
  delete-terms (due ∷ ls) (mixed j , x) = []

  insert-basis : (ls : Labels) → Output (marks ls) → Input (marks ls)
  insert-basis [] x = x
  insert-basis (keep w ∷ ls) (b , x) = b , insert-basis ls x
  insert-basis (due ∷ ls) x = power zero , insert-basis ls x

  d-value : ∀ ls x → run (differential (marks ls)) (single x) ≡ Q.[ d-terms ls x ]
  d-value [] x = refl
  d-value (keep w ∷ ls) (b , x) = extend-single (d-entry false (marks ls)) (b , x)
    ∙ cong (run (row b)) (d-value ls x) ∙ row-list b (d-terms ls x)
  d-value (due ∷ ls) (power j , x) = extend-single (d-entry true (marks ls)) (power j , x)
    ∙ cong (run (row (power j))) (d-value ls x) ∙ row-list (power j) (d-terms ls x)
  d-value (due ∷ ls) (mixed j , x) = extend-single (d-entry true (marks ls)) (mixed j , x)
    ∙ cong₂ _⊕_ (row-single (power (suc j)) x)
      (cong (run (row (mixed j))) (d-value ls x) ∙ row-list (mixed j) (d-terms ls x))

  h-value : ∀ ls x → run (homotopy (marks ls)) (single x) ≡ Q.[ h-terms ls x ]
  h-value [] x = refl
  h-value (keep w ∷ ls) (b , x) = extend-single (h-entry false (marks ls)) (b , x)
    ∙ cong (run (row b)) (h-value ls x) ∙ row-list b (h-terms ls x)
  h-value (due ∷ ls) (power zero , x) = extend-single (h-entry true (marks ls)) (power zero , x)
    ∙ cong (run (row (power zero))) (h-value ls x) ∙ row-list (power zero) (h-terms ls x)
  h-value (due ∷ ls) (power (suc j) , x) =
    extend-single (h-entry true (marks ls)) (power (suc j) , x) ∙ row-single (mixed j) x
  h-value (due ∷ ls) (mixed j , x) = extend-single (h-entry true (marks ls)) (mixed j , x)

  delete-value : ∀ ls x → run (delete (marks ls)) (single x) ≡ Q.[ delete-terms ls x ]
  delete-value [] x = refl
  delete-value (keep w ∷ ls) (b , x) = extend-single (delete-entry false (marks ls)) (b , x)
    ∙ cong (run (row b)) (delete-value ls x) ∙ row-list b (delete-terms ls x)
  delete-value (due ∷ ls) (power zero , x) =
    extend-single (delete-entry true (marks ls)) (power zero , x) ∙ delete-value ls x
  delete-value (due ∷ ls) (power (suc j) , x) =
    extend-single (delete-entry true (marks ls)) (power (suc j) , x)
  delete-value (due ∷ ls) (mixed j , x) =
    extend-single (delete-entry true (marks ls)) (mixed j , x)

  insert-value : ∀ ls x → run (insert (marks ls)) (single x) ≡ single (insert-basis ls x)
  insert-value [] x = refl
  insert-value (keep w ∷ ls) (b , x) = extend-single
      (λ { (a , y) → run (row a) (run (insert (marks ls)) (single y)) }) (b , x)
    ∙ cong (run (row b)) (insert-value ls x) ∙ row-single b (insert-basis ls x)
  insert-value (due ∷ ls) x = cong (run (row (power zero))) (insert-value ls x)
    ∙ row-single (power zero) (insert-basis ls x)

  private
    row-up : (l : Label) (ls : Labels) (b : Basis) (x y : Input (marks ls))
      → Up ls x y → Up (l ∷ ls) (b , x) (b , y)
    row-up l ls b x y h =
      (cong (factor-p (weight l) b +_) (fst h) ∙ +-assoc (factor-p (weight l) b) (p ls x) (suc t)) ,
      (cong (factor-q (weight l) b +_) (snd h) ∙ +-assoc (factor-q (weight l) b) (q ls y) t)

    head-up : (ls : Labels) (j : ℕ) (x : Input (marks ls))
      → Up (due ∷ ls) (mixed j , x) (power (suc j) , x)
    head-up ls j x = rotate (suc t) (j · suc t) (p ls x) , +-comm t (q ls x)

  d-grade : ∀ ls x → All (Up ls x) (d-terms ls x)
  d-grade [] x = tt
  d-grade (keep w ∷ ls) (b , x) = all-map (b ,_)
    (λ y → row-up (keep w) ls b x y) (d-terms ls x) (d-grade ls x)
  d-grade (due ∷ ls) (power j , x) = all-map (power j ,_)
    (λ y → row-up due ls (power j) x y) (d-terms ls x) (d-grade ls x)
  d-grade (due ∷ ls) (mixed j , x) = head-up ls j x ,
    all-map (mixed j ,_) (λ y → row-up due ls (mixed j) x y) (d-terms ls x) (d-grade ls x)

  h-grade : ∀ ls x → All (λ y → Up ls y x) (h-terms ls x)
  h-grade [] x = tt
  h-grade (keep w ∷ ls) (b , x) = all-map (b ,_)
    (λ y → row-up (keep w) ls b y x) (h-terms ls x) (h-grade ls x)
  h-grade (due ∷ ls) (power zero , x) = all-map (power zero ,_)
    (λ y → row-up due ls (power zero) y x) (h-terms ls x) (h-grade ls x)
  h-grade (due ∷ ls) (power (suc j) , x) = head-up ls j x , tt
  h-grade (due ∷ ls) (mixed j , x) = tt

  delete-grade : ∀ ls x → All (λ y → (out-p ls y ≡ p ls x) × (out-q ls y ≡ q ls x)) (delete-terms ls x)
  delete-grade [] x = (refl , refl) , tt
  delete-grade (keep w ∷ ls) (b , x) = all-map (b ,_)
    (λ y h → cong (factor-p w b +_) (fst h) , cong (factor-q w b +_) (snd h))
    (delete-terms ls x) (delete-grade ls x)
  delete-grade (due ∷ ls) (power zero , x) = delete-grade ls x
  delete-grade (due ∷ ls) (power (suc j) , x) = tt
  delete-grade (due ∷ ls) (mixed j , x) = tt

  insert-grade : ∀ ls x → (p ls (insert-basis ls x) ≡ out-p ls x) × (q ls (insert-basis ls x) ≡ out-q ls x)
  insert-grade [] x = refl , refl
  insert-grade (keep w ∷ ls) (b , x) = cong (factor-p w b +_) (fst (insert-grade ls x)) ,
    cong (factor-q w b +_) (snd (insert-grade ls x))
  insert-grade (due ∷ ls) x = insert-grade ls x
