{-# OPTIONS --safe --cubical #-}
module Hopf.PolynomialGradient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)

Mask : ℕ → Type
Mask = Vec Bool

-- Coefficients of the basis x^S, S squarefree. For an ordinary F₂
-- polynomial algebra take A = R₀[x₁²,...,xₙ²], not merely R₀.
-- The operators below only copy coefficients or return zero.
module Coeff {ℓ} (A : Type ℓ) (z : A) where
  Poly : ℕ → Type ℓ
  Poly n = Mask n → A

  Form : ℕ → Type ℓ
  Form n = Fin n → Poly n

  ∂ : ∀ {n} → Fin n → Poly n → Poly n
  ∂ fz p (false ∷ s) = p (true ∷ s)
  ∂ fz p (true ∷ s) = z
  ∂ (fs i) p (b ∷ s) = ∂ i (λ t → p (b ∷ t)) s

  Closed : ∀ {n} → Form n → Type ℓ
  Closed f = ∀ i j s → ∂ i (f j) s ≡ ∂ j (f i) s

  ZeroDiagonal : ∀ {n} → Form n → Type ℓ
  ZeroDiagonal f = ∀ i s → ∂ i (f i) s ≡ z

  ∂zero : ∀ {n} (i : Fin n) s → ∂ i (λ _ → z) s ≡ z
  ∂zero fz (false ∷ s) = refl
  ∂zero fz (true ∷ s) = refl
  ∂zero (fs i) (b ∷ s) = ∂zero i s

  gradient-diagonal : ∀ {n} (p : Poly n) → ZeroDiagonal (λ i → ∂ i p)
  gradient-diagonal p fz (false ∷ s) = refl
  gradient-diagonal p fz (true ∷ s) = refl
  gradient-diagonal p (fs i) (b ∷ s) = gradient-diagonal (λ t → p (b ∷ t)) i s

  gradient-closed : ∀ {n} (p : Poly n) → Closed (λ i → ∂ i p)
  gradient-closed p fz fz s = refl
  gradient-closed p fz (fs j) (false ∷ s) = refl
  gradient-closed p fz (fs j) (true ∷ s) = sym (∂zero j s)
  gradient-closed p (fs i) fz (false ∷ s) = refl
  gradient-closed p (fs i) fz (true ∷ s) = ∂zero i s
  gradient-closed p (fs i) (fs j) (b ∷ s) = gradient-closed (λ t → p (b ∷ t)) i j s

  face : ∀ {n} → Form (suc n) → Form n
  face f i s = f (fs i) (false ∷ s)

  -- At the empty mask choose zero. Otherwise take the component indexed
  -- by the first set bit and remove that bit to get its input mask.
  potential : ∀ {n} → Form n → Poly n
  potential f [] = z
  potential f (false ∷ s) = potential (face f) s
  potential f (true ∷ s) = f fz (false ∷ s)

  integrate : ∀ {n} (f : Form n) → Closed f → ZeroDiagonal f
            → ∀ i s → ∂ i (potential f) s ≡ f i s
  integrate f c d fz (false ∷ s) = refl
  integrate f c d fz (true ∷ s) = sym (d fz (false ∷ s))
  integrate f c d (fs i) (true ∷ s) = c (fs i) fz (false ∷ s)
  integrate f c d (fs i) (false ∷ s) = integrate (face f)
    (λ j k t → c (fs j) (fs k) (false ∷ t))
    (λ j t → d (fs j) (false ∷ t)) i s

-- Weight of the squarefree part, excluding the even coefficient.
weight : ∀ {n} → (Fin n → ℕ) → Mask n → ℕ
weight w [] = 0
weight w (false ∷ s) = weight (λ i → w (fs i)) s
weight w (true ∷ s) = w fz + weight (λ i → w (fs i)) s

-- E.g. Good k a says a is supported in even-coefficient degrees d
-- with d + k = q + h (or ≤ a given bound). The component condition
-- shifts by the degree of the variable being integrated. No division,
-- choice of basis for A, or positivity of the weights is required.
module Graded {ℓ ℓ'} (A : Type ℓ) (z : A) (Good : ℕ → A → Type ℓ') where
  open Coeff A z
  potential-graded : ∀ {n} (w : Fin n → ℕ) (f : Form n)
    → (∀ k → Good k z)
    → (∀ i s → Good (w i + weight w s) (f i s))
    → ∀ s → Good (weight w s) (potential f s)
  potential-graded w f gz gf [] = gz 0
  potential-graded w f gz gf (true ∷ s) = gf fz (false ∷ s)
  potential-graded w f gz gf (false ∷ s) = potential-graded
    (λ i → w (fs i)) (face f) gz (λ i t → gf (fs i) (false ∷ t)) s
