{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Lattice.Natural where

open import Cubical.Foundations.Prelude public
  using (SSet; Type; ℓ-zero; _≡_; refl; cong; cong₂; sym; _∙_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat public
  using (ℕ; suc; _+_; _·_; +-zero; +-assoc; +-comm; ·-identityʳ; 0≡m·0; ·-suc; ·-comm; ·-assoc; ·-distribʳ)
open import Cubical.Data.Nat.Order public
  using (_≤_; _<_; ≤-refl; ≤SumLeft; ≤-suc; ≤-·ʳ; ≤-·ˡ; <-irrefl;
    <-·ʳ; <-+-cancelˡ)
  renaming (zero-≤ to z≤; suc-≤-suc to s≤; ≤-trans to trans; ≤-reflexive to by-eq; ≤-+-≤ to infixr 4 _+≤_)
open import Sphere.Lattice.Index public

infixl 7 _⊕_
infixl 8 _⊗_
mutual
  _⊕_ : N → N → N
  a ⊕ b = box (card a + card b) (add a b)
  add : ∀ a b → Witness (card a + card b)
  add z b = tag b
  add (s a) b = cons (a ⊕ b)

mutual
  _⊗_ : N → N → N
  a ⊗ b = box (card a · card b) (times a b)
  times : ∀ a b → Witness (card a · card b)
  times z b = nil
  times (s a) b = tag (b ⊕ (a ⊗ b))

data Comparison (a b : ℕ) : SSet ℓ-zero where
  inl : a ≤ b → Comparison a b
  inr : b < a → Comparison a b

compare : ∀ a b → Comparison (card a) (card b)
compare z b = inl z≤
compare (s a) z = inr (s≤ z≤)
compare (s a) (s b) with compare a b
... | inl p = inl (s≤ p)
... | inr p = inr (s≤ p)

absurd : {A : SSet ℓ-zero} → ⊥ → A
absurd ()

read-cong : ∀ {A : SSet ℓ-zero} (f : A → ℕ) {x y} → x ≐ y → f x ≡ f y
read-cong f rfl = refl

infixr 4 _·≤_
_·≤_ : ∀ {a b c d} → a ≤ b → c ≤ d → a · c ≤ b · d
p ·≤ q = trans (≤-·ʳ p) (≤-·ˡ q)

swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
swap a b c = +-assoc a b c ∙ cong (_+ c) (+-comm a b) ∙ sym (+-assoc b a c)

mix : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
mix a b c d = sym (+-assoc a b _) ∙ cong (a +_) (swap b c d) ∙ +-assoc a c _

sum : ∀ n → (Ix n → ℕ) → ℕ
sum zeroD f = 0
sum (sucD n) f = f first + sum n (λ i → f (next i))

mutual
  total : ∀ n → (Ix n → N) → N
  total n f = box (sum n (λ i → card (f i))) (tally n f)
  tally : ∀ n (f : Ix n → N) → Witness (sum n (λ i → card (f i)))
  tally zeroD f = nil
  tally (sucD n) f = tag (f first ⊕ total n (λ i → f (next i)))

sum-cong : ∀ n (f g : Ix n → ℕ) → (∀ i → f i ≡ g i) → sum n f ≡ sum n g
sum-cong zeroD f g h = refl
sum-cong (sucD n) f g h = cong₂ _+_ (h first) (sum-cong n _ _ λ i → h (next i))

sum-add : ∀ n (f g : Ix n → ℕ) → sum n (λ i → f i + g i) ≡ sum n f + sum n g
sum-add zeroD f g = refl
sum-add (sucD n) f g = cong ((f first + g first) +_)
  (sum-add n (λ j → f (next j)) (λ j → g (next j))) ∙ mix (f first) (g first) _ _

sum-scale : ∀ n (f : Ix n → ℕ) a → sum n f · a ≡ sum n (λ i → f i · a)
sum-scale zeroD f a = refl
sum-scale (sucD n) f a = sym (·-distribʳ (f first) _ a)
  ∙ cong (f first · a +_) (sum-scale n (λ i → f (next i)) a)

transpose : ∀ n m (f : Ix n → Ix m → ℕ) → sum n (λ i → sum m (f i)) ≡ sum m (λ j → sum n (λ i → f i j))
transpose zeroD zeroD f = refl
transpose zeroD (sucD m) f = transpose zeroD m (λ i j → f i (next j))
transpose (sucD n) m f =
  cong (sum m (f first) +_) (transpose n m (λ i → f (next i)))
  ∙ sym (sum-add m (f first) (λ j → sum n (λ i → f (next i) j)))

sum≤ : ∀ n (f g : Ix n → ℕ) → (∀ i → f i ≤ g i) → sum n f ≤ sum n g
sum≤ zeroD f g h = z≤
sum≤ (sucD n) f g h = h first +≤ sum≤ n _ _ (λ i → h (next i))

surplus : ∀ n (f g : Ix n → ℕ) → (∀ i → f i ≤ g i) → ∀ i b → b + f i ≤ g i → b + sum n f ≤ sum n g
surplus (sucD n) f g h first b p =
  trans (by-eq (+-assoc b (f first) _)) (p +≤ sum≤ n _ _ (λ i → h (next i)))
surplus (sucD n) f g h (next i) b p =
  trans (by-eq (swap b (f first) _)) (h first +≤ surplus n _ _ (λ j → h (next j)) i b p)

budget : ∀ n (f g : Ix n → ℕ) a → (∀ i → f i ≤ a + g i) → sum n f ≤ rank n · a + sum n g
budget zeroD f g a h = z≤
budget (sucD n) f g a h = trans (h first +≤ budget n _ _ a (λ i → h (next i)))
  (by-eq (mix a (g first) _ _))
