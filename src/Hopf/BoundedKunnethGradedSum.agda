{-# OPTIONS --safe #-}
module Hopf.BoundedKunnethGradedSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (discreteFin; injSucFin; znots; snotz)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Hopf.BarSplittingLinear using (Space)
import Hopf.BoundedKunnethBasis as Basis

module At (V : Space) where
  open Space V
  module L = Basis.Linear V

  fold : ∀ n → (Fin n → C) → C
  fold zero f = z
  fold (suc n) f = f fz ⊞ fold n (λ i → f (fs i))

  fold-zero : ∀ n (f : Fin n → C) → (∀ i → f i ≡ z) → fold n f ≡ z
  fold-zero zero f gone = refl
  fold-zero (suc n) f gone = cong₂ _⊞_ (gone fz) (fold-zero n (λ i → f (fs i)) (λ i → gone (fs i))) ∙ unit z

  private
    shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
    shuffle a b c d = sym (assoc a b (c ⊞ d)) ∙ cong (a ⊞_)
      (assoc b c d ∙ cong (_⊞ d) (comm b c) ∙ sym (assoc c b d)) ∙ assoc a c (b ⊞ d)

  fold-plus : ∀ n (f g : Fin n → C)
    → fold n (λ i → f i ⊞ g i) ≡ fold n f ⊞ fold n g
  fold-plus zero f g = sym (unit z)
  fold-plus (suc n) f g = cong ((f fz ⊞ g fz) ⊞_)
      (fold-plus n (λ i → f (fs i)) (λ i → g (fs i)))
    ∙ shuffle (f fz) (g fz) (fold n (λ i → f (fs i))) (fold n (λ i → g (fs i)))

  exchange-sums : ∀ n m (f : Fin n → Fin m → C)
    → fold n (λ i → fold m (f i)) ≡ fold m (λ k → fold n (λ i → f i k))
  exchange-sums zero m f = sym (fold-zero m (λ _ → z) (λ _ → refl))
  exchange-sums (suc n) m f = cong (fold m (f fz) ⊞_)
      (exchange-sums n m (λ i k → f (fs i) k))
    ∙ sym (fold-plus m (f fz) (λ k → fold n (λ i → f (fs i) k)))

  single : ∀ n (t : Fin n) (f : Fin n → C) x → f t ≡ x
    → (∀ i → ¬ (i ≡ t) → f i ≡ z) → fold n f ≡ x
  single (suc n) fz f x on off = cong₂ _⊞_ on
    (fold-zero n (λ i → f (fs i)) (λ i → off (fs i) snotz)) ∙ runit x
  single (suc n) (fs t) f x on off = cong₂ _⊞_ (off fz znots)
    (single n t (λ i → f (fs i)) x on (λ i apart → off (fs i) (λ p → apart (injSucFin p)))) ∙ unit x

  scalar : Bool → C → C
  scalar false x = z
  scalar true x = x

  sum-fold : ∀ n (row : Fin n → C) (b : Basis.Bits n)
    → L.sum n row b ≡ fold n (λ i → scalar (b i) (row i))
  sum-fold zero row b = refl
  sum-fold (suc n) row b = choose (b fz)
    where
    choose : (c : Bool) → select c (row fz) (L.sum n (λ i → row (fs i)) (λ i → b (fs i)))
      ≡ scalar c (row fz) ⊞ fold n (λ i → scalar (b (fs i)) (row (fs i)))
    choose false = sum-fold n (λ i → row (fs i)) (λ i → b (fs i))
      ∙ sym (unit (fold n (λ i → scalar (b (fs i)) (row (fs i)))))
    choose true = cong (row fz ⊞_) (sum-fold n (λ i → row (fs i)) (λ i → b (fs i)))

  -- A finite embedding can be used to sum exactly its supported terms.
  -- The proof exchanges a rectangular sum and then removes each delta.
  module Embedding (n m : ℕ) (embed : Fin m → Fin n)
    (injective : ∀ x y → embed x ≡ embed y → x ≡ y) (value : Fin n → C) where
    private
      deltaAt : ∀ i k → Dec (i ≡ embed k) → C
      deltaAt i k (yes _) = value i
      deltaAt i k (no _) = z
      delta : Fin n → Fin m → C
      delta i k = deltaAt i k (discreteFin i (embed k))
      hit : ∀ i k → i ≡ embed k → delta i k ≡ value i
      hit i k p with discreteFin i (embed k)
      ... | yes _ = refl
      ... | no bad = Empty.rec (bad p)
      miss : ∀ i k → ¬ (i ≡ embed k) → delta i k ≡ z
      miss i k bad with discreteFin i (embed k)
      ... | yes p = Empty.rec (bad p)
      ... | no _ = refl
      delta-zero : ∀ i k → value i ≡ z → delta i k ≡ z
      delta-zero i k p with discreteFin i (embed k)
      ... | yes _ = p
      ... | no _ = refl

      row : ∀ i → (Σ[ k ∈ Fin m ] (embed k ≡ i)) ⊎ (value i ≡ z)
        → fold m (delta i) ≡ value i
      row i (inl (k , p)) = single m k (delta i) (value i) (hit i k (sym p))
        (λ l apart → miss i l (λ eqn → apart (sym (injective k l (p ∙ eqn)))))
      row i (inr p) = fold-zero m (delta i) (λ k → delta-zero i k p) ∙ sym p

      column : ∀ k → fold n (λ i → delta i k) ≡ value (embed k)
      column k = single n (embed k) (λ i → delta i k) (value (embed k))
        (hit (embed k) k refl) (λ i → miss i k)

    supported : (∀ i → (Σ[ k ∈ Fin m ] (embed k ≡ i)) ⊎ (value i ≡ z))
      → fold n value ≡ fold m (λ k → value (embed k))
    supported cover = cong (fold n) (funExt λ i → sym (row i (cover i)))
      ∙ exchange-sums n m delta ∙ cong (fold m) (funExt column)
