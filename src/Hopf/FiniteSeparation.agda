{-# OPTIONS --safe #-}
module Hopf.FiniteSeparation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as E
import Cubical.Data.SumFin as F
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Hopf.BarSplittingLinear using (Space)

-- Finite linear separation by successively adjoining vectors to a
-- subspace avoiding x.  Membership can carry data (e.g. preimages).
module Separate (V : Space) (x : Space.C V) where
  open Space V
  record Subspace : Type₁ where
    field
      P : C → Type
      dec : ∀ y → Dec (P y)
      base : P z
      plus : ∀ y w → P y → P w → P (y ⊞ w)
      avoid : ¬ P x
    covered : C → Type
    covered y = P y ⊎ P (x ⊞ y)

  private
    open Subspace
    _⊆_ : Subspace → Subspace → Type
    U ⊆ W = ∀ y → P U y → P W y
    mono : ∀ U W → U ⊆ W → ∀ y → covered U y → covered W y
    mono U W h y (inl a) = inl (h y a)
    mono U W h y (inr a) = inr (h (x ⊞ y) a)

    module Extend (U : Subspace) (u : C) (miss : ¬ P U (u ⊞ x)) where
      W : Subspace
      P W y = P U y ⊎ P U (u ⊞ y)
      dec W y with dec U y | dec U (u ⊞ y)
      ... | yes a | _ = yes (inl a)
      ... | _ | yes a = yes (inr a)
      ... | no f | no g = no λ { (inl a) → f a ; (inr b) → g b }
      base W = inl (base U)
      plus W y w (inl a) (inl b) = inl (plus U y w a b)
      plus W y w (inl a) (inr b) = inr (subst (P U) (exchange y u w) (plus U y (u ⊞ w) a b))
      plus W y w (inr a) (inl b) = inr (subst (P U) (sym (assoc u y w)) (plus U (u ⊞ y) w a b))
      plus W y w (inr a) (inr b) = inl (subst (P U)
        (sym (assoc u y (u ⊞ w)) ∙ cong (u ⊞_) (exchange y u w) ∙ twice u (y ⊞ w))
        (plus U (u ⊞ y) (u ⊞ w) a b))
      avoid W (inl a) = avoid U a
      avoid W (inr a) = miss a

    cover : ∀ (S : Subspace) n (f : F.Fin n → C) → Σ[ U ∈ Subspace ] ((S ⊆ U) × ((i : F.Fin n) → covered U (f i)))
    cover S zero f = S , (λ _ a → a) , λ ()
    cover S (suc n) f with cover S n (λ i → f (F.fsuc i))
    ... | U , le , ok with dec U (f F.fzero ⊞ x)
    ... | yes b = U , le , λ { F.fzero → inr (subst (P U) (comm (f F.fzero) x) b) ; (F.fsuc i) → ok i }
    ... | no miss = W , (λ y a → inc y (le y a)) , λ
      { F.fzero → inl (inr (subst (P U) (sym (double u)) (base U)))
      ; (F.fsuc i) → mono U W inc (f (F.fsuc i)) (ok i) }
      where
      u = f F.fzero
      W = Extend.W U u miss
      inc : U ⊆ W
      inc _ a = inl a

  record Witness (S : Subspace) : Type where
    field
      bit : C → Bool
      linear : ∀ y w → bit (y ⊞ w) ≡ bit y ⊕ bit w
      kernel : ∀ y → P S y → bit y ≡ false
      nonzero : bit x ≡ true

  private
    finish : ∀ S U → S ⊆ U → ((y : C) → covered U y) → Witness S
    finish S U le coveredAll = record { bit = b ; linear = linear ; kernel = λ y p → inside y (le y p) ; nonzero = outside x (subst (P U) (sym (double x)) (base U)) }
      where
      b : C → Bool
      b y with dec U y
      ... | yes _ = false
      ... | no _ = true
      inside : ∀ y → P U y → b y ≡ false
      inside y p with dec U y
      ... | yes _ = refl
      ... | no n = E.rec (n p)
      outside : ∀ y → P U (x ⊞ y) → b y ≡ true
      outside y p with dec U y
      ... | yes q = E.rec (avoid U (subst (P U) (sym (assoc x y y) ∙ cong (x ⊞_) (double y) ∙ runit x)
          (plus U (x ⊞ y) y p q)))
      ... | no _ = refl
      linear : ∀ y w → b (y ⊞ w) ≡ b y ⊕ b w
      linear y w with coveredAll y | coveredAll w
      ... | inl a | inl c = inside _ (plus U y w a c) ∙ sym (cong₂ _⊕_ (inside y a) (inside w c))
      ... | inl a | inr c = outside _ (subst (P U) (exchange y x w) (plus U y (x ⊞ w) a c))
        ∙ sym (cong₂ _⊕_ (inside y a) (outside w c))
      ... | inr a | inl c = outside _ (subst (P U) (sym (assoc x y w)) (plus U (x ⊞ y) w a c))
        ∙ sym (cong₂ _⊕_ (outside y a) (inside w c))
      ... | inr a | inr c = inside _ (subst (P U)
        (sym (assoc x y (x ⊞ w)) ∙ cong (x ⊞_) (exchange y x w) ∙ twice x (y ⊞ w))
        (plus U (x ⊞ y) (x ⊞ w) a c)) ∙ sym (cong₂ _⊕_ (outside y a) (outside w c))

  separate : isFinOrd C → (S : Subspace) → Witness S
  separate (n , e) S with cover S n (invEq e)
  ... | U , le , ok = finish S U le λ y → subst (covered U) (retEq e y) (ok (e .fst y))
