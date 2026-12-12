{-# OPTIONS --safe #-}
module Hopf.SquareTwoAssociative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Vec using ([]; _∷_)
open import Cubical.Data.FinData.Base renaming (zero to fz; suc to fs)
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.SquareOneDerivative using (module Descent)
open import Hopf.SquareOneAdem using (ademD)
open Descent ademD using (derivative)
open import Hopf.SquareTwoTotal
import Hopf.SquareTwoCoefficient as B
open import Hopf.F2Expressions using (var; _⊕e_; module Solve)

-- Coassociativity of ξ₂⊗1 + ξ₁²⊗ξ₁ + 1⊗ξ₂ follows from
-- the derivation identities for D and D². The latter uses characteristic
-- two to cancel the two middle Leibniz terms.
tri : Total → Total → Total → Total → Total
tri a ea b eb = (ea ⋆ b ⊞ D (D a) ⋆ D b) ⊞ a ⋆ eb

coassoc : ∀ a ea b eb c ec
  → tri a ea (b ⋆ c) (tri b eb c ec)
   ≡ tri (a ⋆ b) (tri a ea b eb) c ec
coassoc a ea b eb c ec = expand-left ∙ rearrange ∙ sym expand-right
  where
  t₀ = (ea ⋆ b) ⋆ c
  t₁ = (D (D a) ⋆ D b) ⋆ c
  t₂ = (D (D a) ⋆ b) ⋆ D c
  t₃ = (a ⋆ eb) ⋆ c
  t₄ = (a ⋆ D (D b)) ⋆ D c
  t₅ = (a ⋆ b) ⋆ ec

  expand-left : tri a ea (b ⋆ c) (tri b eb c ec)
    ≡ (t₀ ⊞ (t₁ ⊞ t₂)) ⊞ ((t₃ ⊞ t₄) ⊞ t₅)
  expand-left = cong₂ _⊞_
    (cong₂ _⊞_ (M.prodAssoc ea b c)
      (cong (D (D a) ⋆_) (derivation b c)
        ∙ M.prodDistR+ (D (D a)) (D b ⋆ c) (b ⋆ D c)
        ∙ cong₂ _⊞_ (M.prodAssoc (D (D a)) (D b) c) (M.prodAssoc (D (D a)) b (D c))))
    (M.prodDistR+ a (eb ⋆ c ⊞ D (D b) ⋆ D c) (b ⋆ ec)
      ∙ cong₂ _⊞_ (M.prodDistR+ a (eb ⋆ c) (D (D b) ⋆ D c)) refl
      ∙ cong₂ _⊞_ (cong₂ _⊞_ (M.prodAssoc a eb c) (M.prodAssoc a (D (D b)) (D c)))
          (M.prodAssoc a b ec))

  expand-right : tri (a ⋆ b) (tri a ea b eb) c ec
    ≡ (((t₀ ⊞ t₁) ⊞ t₃) ⊞ (t₂ ⊞ t₄)) ⊞ t₅
  expand-right = cong₂ _⊞_ (cong₂ _⊞_ refl (cong (_⋆ D c) (second-derivation a b))) refl

  rearrange : (t₀ ⊞ (t₁ ⊞ t₂)) ⊞ ((t₃ ⊞ t₄) ⊞ t₅)
    ≡ (((t₀ ⊞ t₁) ⊞ t₃) ⊞ (t₂ ⊞ t₄)) ⊞ t₅
  rearrange = Solve.solve space (t₀ ∷ t₁ ∷ t₂ ∷ t₃ ∷ t₄ ∷ t₅ ∷ [])
    ((v₀ ⊕e (v₁ ⊕e v₂)) ⊕e ((v₃ ⊕e v₄) ⊕e v₅))
    ((((v₀ ⊕e v₁) ⊕e v₃) ⊕e (v₂ ⊕e v₄)) ⊕e v₅) refl
    where
    v₀ = var fz
    v₁ = var (fs fz)
    v₂ = var (fs (fs fz))
    v₃ = var (fs (fs (fs fz)))
    v₄ = var (fs (fs (fs (fs fz))))
    v₅ = var (fs (fs (fs (fs (fs fz)))))

raw : ∀ {n} → Raw n → Total
raw a = embed Q.[ a ]
E : ∀ {n} → Raw n → Total
E a = embed (B.ε a)

private
  left-rule : ∀ m n (a : Raw m) (b : Raw n)
    → embed (B.left m n (B.ε a) Q.[ b ]) ≡ E a ⋆ raw b
  left-rule zero n a b = embed-zero (B.down n)
    ∙ sym (cong (_⋆ raw b) (cong embed (B.small a (≤-suc (≤-suc ≤-refl))) ∙ embed-zero 0))
  left-rule (suc zero) n a b = embed-zero (B.down (suc n))
    ∙ sym (cong (_⋆ raw b) (cong embed (B.small a (≤-suc ≤-refl)) ∙ embed-zero 0))
  left-rule (suc (suc zero)) n a b = embed-zero (B.down (suc (suc n)))
    ∙ sym (cong (_⋆ raw b) (cong embed (B.small a ≤-refl) ∙ embed-zero 0))
  left-rule (suc (suc (suc m))) n a b = refl

  right-rule : ∀ m n (a : Raw m) (b : Raw n)
    → embed (B.right m n Q.[ a ] (B.ε b)) ≡ raw a ⋆ E b
  right-rule m zero a b = embed-zero (B.down (m + 0))
    ∙ sym (cong (raw a ⋆_) (cong embed (B.small b (≤-suc (≤-suc ≤-refl))) ∙ embed-zero 0))
  right-rule m (suc zero) a b = embed-zero (B.down (m + 1))
    ∙ sym (cong (raw a ⋆_) (cong embed (B.small b (≤-suc ≤-refl)) ∙ embed-zero 0))
  right-rule m (suc (suc zero)) a b = embed-zero (B.down (m + 2))
    ∙ sym (cong (raw a ⋆_) (cong embed (B.small b ≤-refl) ∙ embed-zero 0))
  right-rule m (suc (suc (suc n))) a b = embed-cast (B.right-grade m n) (Q.[ a ] *A B.ε b)

  cross-rule : ∀ m n (a : Raw m) (b : Raw n)
    → embed (B.cross m n Q.[ a ] Q.[ b ]) ≡ D (D (raw a)) ⋆ D (raw b)
  cross-rule zero n a b = embed-zero (B.down n)
    ∙ sym (cong (_⋆ D (raw b)) (cong embed (d-small (derivative Q.[ a ])) ∙ embed-zero 0))
  cross-rule (suc zero) n a b = embed-zero (B.down (suc n))
    ∙ sym (cong (_⋆ D (raw b)) (cong embed (d-small (derivative Q.[ a ])) ∙ embed-zero 0))
  cross-rule (suc (suc m)) zero a b = embed-zero (B.down (suc (suc m) + 0))
    ∙ sym (cong (D (D (raw a)) ⋆_) (cong embed (d-small Q.[ b ]) ∙ embed-zero 0))
  cross-rule (suc (suc m)) (suc n) a b = embed-cast (B.cross-grade m n)
    (derivative (derivative Q.[ a ]) *A derivative Q.[ b ])

e-product : ∀ {m n} (a : Raw m) (b : Raw n)
  → E (mul a b) ≡ tri (raw a) (E a) (raw b) (E b)
e-product {m} {n} a b = embed-add _ _
  ∙ cong₂ _⊞_ (embed-add _ _ ∙ cong₂ _⊞_ (left-rule m n a b) (cross-rule m n a b)) (right-rule m n a b)

associative : B.Associative
associative {h} {i} {j} a b c = reflect (cong B.down (+-assoc h i j))
  (e-product a (mul b c)
    ∙ cong (tri (raw a) (E a) (raw b ⋆ raw c)) (e-product b c)
    ∙ coassoc (raw a) (E a) (raw b) (E b) (raw c) (E c)
    ∙ cong (λ e → tri (raw a ⋆ raw b) e (raw c) (E c)) (sym (e-product a b))
    ∙ sym (e-product (mul a b) c))
