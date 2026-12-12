{-# OPTIONS --safe #-}
module Hopf.SquareTwoContraction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec using ([]; _∷_)
open import Cubical.Data.FinData.Base renaming (zero to fz; suc to fs)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.F2Expressions using (Expr; nil; var; _⊕e_; module Solve)

-- r and s are right multiplication by Sq¹ and Sq².  D is the
-- already constructed lowering derivation. E is the ξ₂ coefficient.
-- These are the only identities needed by the explicit contraction.
record Rules (V : Space) : Type where
  private module V = Space V
  field
    r s D E : V.C → V.C
    r+ : ∀ x y → r (x V.⊞ y) ≡ r x V.⊞ r y
    s+ : ∀ x y → s (x V.⊞ y) ≡ s x V.⊞ s y
    D+ : ∀ x y → D (x V.⊞ y) ≡ D x V.⊞ D y
    r² : ∀ x → r (r x) ≡ V.z
    s² : ∀ x → s (s x) ≡ r (s (r x))
    Dr : ∀ x → D (r x) ≡ r (D x) V.⊞ x
    Ds : ∀ x → D (s x) ≡ s (D x) V.⊞ r x
    Er : ∀ x → E (r x) ≡ r (E x) V.⊞ D (D x)
    Es : ∀ x → E (s x) ≡ s (E x) V.⊞ r (D (D x))

module Contract (V : Space) (R : Rules V) where
  open Space V
  open Rules R
  private
    module F = Solve V
    v₀ : ∀ {n} → Expr (suc n)
    v₀ = var fz
    v₁ : ∀ {n} → Expr (suc (suc n))
    v₁ = var (fs fz)
    v₂ : ∀ {n} → Expr (suc (suc (suc n)))
    v₂ = var (fs (fs fz))
    v₃ : ∀ {n} → Expr (suc (suc (suc (suc n))))
    v₃ = var (fs (fs (fs fz)))
    v₄ : ∀ {n} → Expr (suc (suc (suc (suc (suc n)))))
    v₄ = var (fs (fs (fs (fs fz))))
    v₅ : ∀ {n} → Expr (suc (suc (suc (suc (suc (suc n))))))
    v₅ = var (fs (fs (fs (fs (fs fz)))))

    cancel-middle : ∀ a b c → (a ⊞ b) ⊞ (b ⊞ c) ≡ a ⊞ c
    cancel-middle a b c = F.solve (a ∷ b ∷ c ∷ [])
      ((v₀ ⊕e v₁) ⊕e (v₁ ⊕e v₂)) (v₀ ⊕e v₂) refl
    cancel-last : ∀ a b → (a ⊞ b) ⊞ b ≡ a
    cancel-last a b = F.solve (a ∷ b ∷ []) ((v₀ ⊕e v₁) ⊕e v₁) v₀ refl

    linear-zero : ∀ (f : C → C) → (∀ x y → f (x ⊞ y) ≡ f x ⊞ f y) → f z ≡ z
    linear-zero f lin = cong f (sym (unit z)) ∙ lin z z ∙ double (f z)
    rz = linear-zero r r+
    sz = linear-zero s s+

  D² D³ D⁴ D⁵ : C → C
  D² x = D (D x)
  D³ x = D (D² x)
  D⁴ x = D² (D² x)
  D⁵ x = D (D⁴ x)

  private
    D²+ : ∀ x y → D² (x ⊞ y) ≡ D² x ⊞ D² y
    D²+ x y = cong D (D+ x y) ∙ D+ (D x) (D y)
    D²r : ∀ x → D² (r x) ≡ r (D² x)
    D²r x = cong D (Dr x) ∙ D+ (r (D x)) x
      ∙ cong (_⊞ D x) (Dr (D x)) ∙ cancel-last (r (D² x)) (D x)
    D³r : ∀ x → D³ (r x) ≡ r (D³ x) ⊞ D² x
    D³r x = cong D (D²r x) ∙ Dr (D² x)
    D⁴r : ∀ x → D⁴ (r x) ≡ r (D⁴ x)
    D⁴r x = cong D² (D²r x) ∙ D²r (D² x)
    D⁵r : ∀ x → D⁵ (r x) ≡ r (D⁵ x) ⊞ D⁴ x
    D⁵r x = cong D (D⁴r x) ∙ Dr (D⁴ x)
    D²s : ∀ x → D² (s x) ≡ s (D² x) ⊞ x
    D²s x = cong D (Ds x) ∙ D+ (s (D x)) (r x)
      ∙ cong₂ _⊞_ (Ds (D x)) (Dr x) ∙ cancel-middle (s (D² x)) (r (D x)) x
    D⁴s : ∀ x → D⁴ (s x) ≡ s (D⁴ x)
    D⁴s x = cong D² (D²s x) ∙ D²+ (s (D² x)) x
      ∙ cong (_⊞ D² x) (D²s (D² x)) ∙ cancel-last (s (D⁴ x)) (D² x)
    D⁵s : ∀ x → D⁵ (s x) ≡ s (D⁵ x) ⊞ r (D⁴ x)
    D⁵s x = cong D (D⁴s x) ∙ Ds (D⁴ x)
    D²Er : ∀ x → D² (E (r x)) ≡ r (D² (E x)) ⊞ D⁴ x
    D²Er x = cong D² (Er x) ∙ D²+ (r (E x)) (D² x) ∙ cong (_⊞ D⁴ x) (D²r (E x))
    D³Er : ∀ x → D³ (E (r x)) ≡ (r (D³ (E x)) ⊞ D² (E x)) ⊞ D⁵ x
    D³Er x = cong D (D²Er x) ∙ D+ (r (D² (E x))) (D⁴ x) ∙ cong (_⊞ D⁵ x) (Dr (D² (E x)))
    D²Es : ∀ x → D² (E (s x)) ≡ (s (D² (E x)) ⊞ E x) ⊞ r (D⁴ x)
    D²Es x = cong D² (Es x) ∙ D²+ (s (E x)) (r (D² x)) ∙ cong₂ _⊞_ (D²s (E x)) (D²r (D² x))
    D³Es : ∀ x → D³ (E (s x)) ≡ ((s (D³ (E x)) ⊞ r (D² (E x))) ⊞ D (E x)) ⊞ (r (D⁵ x) ⊞ D⁴ x)
    D³Es x = cong D (D²Es x) ∙ D+ (s (D² (E x)) ⊞ E x) (r (D⁴ x))
      ∙ cong₂ _⊞_ (D+ (s (D² (E x))) (E x) ∙ cong (_⊞ D (E x)) (Ds (D² (E x)))) (Dr (D⁴ x))

  rs rsr top : C → C
  rs x = r (s x)
  rsr x = r (s (r x))
  top x = rsr (s x)

  private
    rs+ : ∀ x y → rs (x ⊞ y) ≡ rs x ⊞ rs y
    rs+ x y = cong r (s+ x y) ∙ r+ (s x) (s y)
    rsr+ : ∀ x y → rsr (x ⊞ y) ≡ rsr x ⊞ rsr y
    rsr+ x y = cong rs (r+ x y) ∙ rs+ (r x) (r y)
    rss : ∀ x → rs (s x) ≡ z
    rss x = cong r (s² x) ∙ r² (s (r x))
    rsrr : ∀ x → rsr (r x) ≡ z
    rsrr x = cong rs (r² x) ∙ cong r sz ∙ rz
    stop : ∀ x → s (rsr x) ≡ top x
    stop x = sym (cong s (s² x)) ∙ s² (s x)

  -- Net degree −2. Every term uses only finitely many D and E calls.
  P : C → C
  P x = D² x ⊞ (r (E x) ⊞ (rs (D⁵ x) ⊞ (rs (D² (E x)) ⊞ rsr (D³ (E x)))))
  H : C → C
  H x = D² x ⊞ (s (D (E x) ⊞ D⁴ x) ⊞ rsr (D³ (E x)))

  kills-r : ∀ x → P (r x) ≡ z
  kills-r x = cong₂ _⊞_ (D²r x) (cong₂ _⊞_ e₁ (cong₂ _⊞_ e₂ (cong₂ _⊞_ e₃ e₄))) ∙ cancel
    where
    a = r (D² x)
    b = rsr (D⁵ x)
    c = rs (D⁴ x)
    d = rsr (D² (E x))
    e₁ : r (E (r x)) ≡ a
    e₁ = cong r (Er x) ∙ r+ (r (E x)) (D² x) ∙ cong (_⊞ a) (r² (E x)) ∙ unit a
    e₂ : rs (D⁵ (r x)) ≡ b ⊞ c
    e₂ = cong rs (D⁵r x) ∙ rs+ (r (D⁵ x)) (D⁴ x)
    e₃ : rs (D² (E (r x))) ≡ d ⊞ c
    e₃ = cong rs (D²Er x) ∙ rs+ (r (D² (E x))) (D⁴ x)
    e₄ : rsr (D³ (E (r x))) ≡ d ⊞ b
    e₄ = cong rsr (D³Er x) ∙ rsr+ (r (D³ (E x)) ⊞ D² (E x)) (D⁵ x)
      ∙ cong (_⊞ b) (rsr+ (r (D³ (E x))) (D² (E x)) ∙ cong (_⊞ d) (rsrr (D³ (E x))) ∙ unit d)
    cancel : a ⊞ (a ⊞ ((b ⊞ c) ⊞ ((d ⊞ c) ⊞ (d ⊞ b)))) ≡ z
    cancel = F.solve (a ∷ b ∷ c ∷ d ∷ [])
      (v₀ ⊕e (v₀ ⊕e ((v₁ ⊕e v₂) ⊕e ((v₃ ⊕e v₂) ⊕e (v₃ ⊕e v₁))))) nil refl

  reads-s : ∀ x → P (s x) ≡ x ⊞ s (H x)
  reads-s x = cong₂ _⊞_ (D²s x) (cong₂ _⊞_ e₁ (cong₂ _⊞_ e₂ (cong₂ _⊞_ e₃ e₄)))
    ∙ rearrange ∙ cong (x ⊞_) (sym h)
    where
    a = s (D² x)
    b = rs (E x)
    c = rsr (D⁴ x)
    d = top (D³ (E x))
    e = rsr (D (E x))
    e₁ : r (E (s x)) ≡ b
    e₁ = cong r (Es x) ∙ r+ (s (E x)) (r (D² x)) ∙ cong (b ⊞_) (r² (D² x)) ∙ runit b
    e₂ : rs (D⁵ (s x)) ≡ c
    e₂ = cong rs (D⁵s x) ∙ rs+ (s (D⁵ x)) (r (D⁴ x)) ∙ cong (_⊞ c) (rss (D⁵ x)) ∙ unit c
    e₃ : rs (D² (E (s x))) ≡ b ⊞ c
    e₃ = cong rs (D²Es x) ∙ rs+ (s (D² (E x)) ⊞ E x) (r (D⁴ x))
      ∙ cong (_⊞ c) (rs+ (s (D² (E x))) (E x) ∙ cong (_⊞ b) (rss (D² (E x))) ∙ unit b)
    e₄ : rsr (D³ (E (s x))) ≡ (d ⊞ e) ⊞ c
    e₄ = cong rsr (D³Es x)
      ∙ rsr+ ((s (D³ (E x)) ⊞ r (D² (E x))) ⊞ D (E x)) (r (D⁵ x) ⊞ D⁴ x)
      ∙ cong₂ _⊞_ (rsr+ (s (D³ (E x)) ⊞ r (D² (E x))) (D (E x))
        ∙ cong (_⊞ e) (rsr+ (s (D³ (E x))) (r (D² (E x))) ∙ cong (d ⊞_) (rsrr (D² (E x))) ∙ runit d))
        (rsr+ (r (D⁵ x)) (D⁴ x) ∙ cong (_⊞ c) (rsrr (D⁵ x)) ∙ unit c)
    h : s (H x) ≡ a ⊞ ((e ⊞ c) ⊞ d)
    h = s+ (D² x) (s (D (E x) ⊞ D⁴ x) ⊞ rsr (D³ (E x)))
      ∙ cong (a ⊞_) (s+ (s (D (E x) ⊞ D⁴ x)) (rsr (D³ (E x)))
        ∙ cong₂ _⊞_ (s² (D (E x) ⊞ D⁴ x) ∙ rsr+ (D (E x)) (D⁴ x)) (stop (D³ (E x))))
    rearrange : (a ⊞ x) ⊞ (b ⊞ (c ⊞ ((b ⊞ c) ⊞ ((d ⊞ e) ⊞ c)))) ≡ x ⊞ (a ⊞ ((e ⊞ c) ⊞ d))
    rearrange = F.solve (a ∷ x ∷ b ∷ c ∷ d ∷ e ∷ [])
      ((v₀ ⊕e v₁) ⊕e (v₂ ⊕e (v₃ ⊕e ((v₂ ⊕e v₃) ⊕e ((v₄ ⊕e v₅) ⊕e v₃)))))
      (v₁ ⊕e (v₀ ⊕e ((v₅ ⊕e v₃) ⊕e v₄))) refl

  exact : ∀ x y → s x ≡ r y → x ≡ s (H x)
  exact x y p = recover x (s (H x)) (sym (reads-s x) ∙ cong P p ∙ kills-r y)
