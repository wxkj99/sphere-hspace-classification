{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelLinear where

-- Concrete linear extension and extensionality for the existing free F₂
-- list quotient.  All later Borel model maps use this same carrier.

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under)
open import Hopf.StableRecognitionParity using (module Free)

zeroF : {A : Type} → F₂ A
zeroF {A} = Free.zeroF A

infixl 6 _⊕_
_⊕_ : {A : Type} → F₂ A → F₂ A → F₂ A
_⊕_ {A} = Free._⊕F_ A

single : {A : Type} → A → F₂ A
single a = Q.[ a ∷ [] ]

runit : {A : Type} (v : F₂ A) → v ⊕ zeroF ≡ v
runit {A} = Free.runit A

assoc : {A : Type} (u v w : F₂ A) → (u ⊕ v) ⊕ w ≡ u ⊕ (v ⊕ w)
assoc {A} = Free.assoc A

double : {A : Type} (v : F₂ A) → v ⊕ v ≡ zeroF
double {A} = Free.double A

comm : {A : Type} (v w : F₂ A) → v ⊕ w ≡ w ⊕ v
comm {A} v w = Free.sum-zero A (v ⊕ w) (w ⊕ v)
  (assoc v w (w ⊕ v)
  ∙ cong (v ⊕_) (sym (assoc w w v))
  ∙ cong (λ z → v ⊕ (z ⊕ v)) (double w)
  ∙ double v)

interchange : {A : Type} (a b c e : F₂ A)
  → (a ⊕ b) ⊕ (c ⊕ e) ≡ (a ⊕ c) ⊕ (b ⊕ e)
interchange a b c e = assoc a b (c ⊕ e)
  ∙ cong (a ⊕_) (sym (assoc b c e))
  ∙ cong (λ z → a ⊕ (z ⊕ e)) (comm b c)
  ∙ cong (a ⊕_) (assoc c b e)
  ∙ sym (assoc a c (b ⊕ e))

cancel-middle : {A : Type} (a b c : F₂ A)
  → (a ⊕ b) ⊕ (b ⊕ c) ≡ a ⊕ c
cancel-middle a b c = assoc a b (b ⊕ c)
  ∙ cong (a ⊕_) (sym (assoc b b c))
  ∙ cong (λ z → a ⊕ (z ⊕ c)) (double b)

record Linear (A B : Type) : Type where
  field
    run : F₂ A → F₂ B
    zero-law : run zeroF ≡ zeroF
    add-law : (u v : F₂ A) → run (u ⊕ v) ≡ run u ⊕ run v
open Linear public

linear-ext : {A B : Type} (f g : Linear A B)
  → ((a : A) → run f (single a) ≡ run g (single a))
  → (v : F₂ A) → run f v ≡ run g v
linear-ext {A} {B} f g on-basis = Q.elimProp (λ _ → Q.squash/ _ _) on-list
  where
  on-list : (xs : List A) → run f Q.[ xs ] ≡ run g Q.[ xs ]
  on-list [] = zero-law f ∙ sym (zero-law g)
  on-list (x ∷ xs) = add-law f (single x) Q.[ xs ]
    ∙ cong₂ _⊕_ (on-basis x) (on-list xs)
    ∙ sym (add-law g (single x) Q.[ xs ])

module Extension {A B : Type} (f : A → F₂ B) where
  sum : List A → F₂ B
  sum [] = zeroF
  sum (x ∷ xs) = f x ⊕ sum xs

  private
    respects : {xs ys : List A} → Move xs ys → sum xs ≡ sum ys
    respects (swap x y xs) = sym (assoc (f x) (f y) (sum xs))
      ∙ cong (_⊕ sum xs) (comm (f x) (f y))
      ∙ assoc (f y) (f x) (sum xs)
    respects (twice x xs) = sym (assoc (f x) (f x) (sum xs))
      ∙ cong (_⊕ sum xs) (double (f x))
    respects (under x p) = cong (f x ⊕_) (respects p)

    append : (xs ys : List A) → sum (xs ++ ys) ≡ sum xs ⊕ sum ys
    append [] ys = refl
    append (x ∷ xs) ys = cong (f x ⊕_) (append xs ys)
      ∙ sym (assoc (f x) (sum xs) (sum ys))

  extended : Linear A B
  run extended = Q.rec Q.squash/ sum (λ _ _ → respects)
  zero-law extended = refl
  add-law extended = Q.elimProp2 (λ _ _ → Q.squash/ _ _) λ xs ys →
    cong (run extended) (Free.add-on A xs ys) ∙ append xs ys

  on-single : (a : A) → run extended (single a) ≡ f a
  on-single a = runit (f a)

extend : {A B : Type} → (A → F₂ B) → Linear A B
extend = Extension.extended

extend-single : {A B : Type} (f : A → F₂ B) (a : A)
  → run (extend f) (single a) ≡ f a
extend-single = Extension.on-single

idL : {A : Type} → Linear A A
run idL v = v
zero-law idL = refl
add-law idL u v = refl

zeroL : {A B : Type} → Linear A B
run zeroL _ = zeroF
zero-law zeroL = refl
add-law zeroL u v = refl

infixr 9 _∘L_
_∘L_ : {A B C : Type} → Linear B C → Linear A B → Linear A C
run (f ∘L g) v = run f (run g v)
zero-law (f ∘L g) = cong (run f) (zero-law g) ∙ zero-law f
add-law (f ∘L g) u v = cong (run f) (add-law g u v)
  ∙ add-law f (run g u) (run g v)

infixl 6 _+L_
_+L_ : {A B : Type} → Linear A B → Linear A B → Linear A B
run (f +L g) v = run f v ⊕ run g v
zero-law (f +L g) = cong₂ _⊕_ (zero-law f) (zero-law g)
add-law (f +L g) u v = cong₂ _⊕_ (add-law f u v) (add-law g u v)
  ∙ interchange (run f u) (run f v) (run g u) (run g v)

row : {A B : Type} → B → Linear A (B × A)
row b = extend (λ a → single (b , a))

row-single : {A B : Type} (b : B) (a : A)
  → run (row b) (single a) ≡ single (b , a)
row-single b a = extend-single (λ x → single (b , x)) a

-- It suffices to prove the claimed formula on each basis element in a row.
on-row : {A B C : Type} (f : Linear (B × A) C) (b : B) (g : Linear A C)
  → ((a : A) → run f (single (b , a)) ≡ run g (single a))
  → (v : F₂ A) → run f (run (row b) v) ≡ run g v
on-row f b g given = linear-ext (f ∘L row b) g
  (λ a → cong (run f) (row-single b a) ∙ given a)
