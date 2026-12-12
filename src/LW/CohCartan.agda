{-# OPTIONS --safe --lossy-unification #-}
module LW.CohCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat using (RP∞' ; RP∞'∙ ; EM₁-ℤ/2→RP∞')
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.Steenrod.Base using (S ; ∑RP∞' ; ∑RP∞'const)
open import LW.Steenrod.MasterTheorem using (S-Cartan ; S-CartanPath)
open import LW.CohBase
open PlusBis

private
  variable
    ℓ : Level

-- The reassociation/commutation of the four degrees. This is exactly the
-- Bool instance of LW's Cartan degree path, hence no sign convention changes.
Cartan-degree : (n m : ℕ)
  → ((n +' n) +' (m +' m)) ≡ ((n +' m) +' (n +' m))
Cartan-degree n m = S-CartanPath (RP∞'∙ ℓ-zero) (λ _ → n) (λ _ → m)

opaque
  -- Generic transport bookkeeping, instantiated only once with mod-two cup.
  binary-subst : (A : ℕ → Type ℓ)
    (op : (a b : ℕ) → A a → A b → A (a +' b))
    (a b a' : ℕ) (p : a ≡ a') (b' : ℕ) (q : b ≡ b')
    (r : (a +' b) ≡ (a' +' b')) (u : A a) (v : A b)
    → subst A r (op a b u v) ≡ op a' b' (subst A p u) (subst A q v)
  binary-subst A op a b = J> J> λ r u v →
    cong (λ r → subst A r (op a b u v)) (isSetℕ _ _ r refl)
    ∙ transportRefl (op a b u v)
    ∙ cong₂ (op a b) (sym (transportRefl u)) (sym (transportRefl v))

  cup-subst : (a b a' : ℕ) (p : a ≡ a') (b' : ℕ) (q : b ≡ b')
    (r : (a +' b) ≡ (a' +' b')) (u : EM ℤ/2 a) (v : EM ℤ/2 b)
    → subst (EM ℤ/2) r (⌣ₖ₂ {n = a} {m = b} u v)
      ≡ ⌣ₖ₂ {n = a'} {m = b'} (subst (EM ℤ/2) p u) (subst (EM ℤ/2) q v)
  cup-subst = binary-subst (EM ℤ/2) (λ a b → ⌣ₖ₂ {n = a} {m = b})

  totalEM-Cartan : (n m : ℕ) (x : EM ℤ/2 1) (y : EM ℤ/2 n) (z : EM ℤ/2 m)
    → totalEM (n +' m) x (⌣ₖ₂ {n = n} {m = m} y z)
      ≡ subst (EM ℤ/2) (Cartan-degree n m)
          (⌣ₖ₂ {n = n +' n} {m = m +' m} (totalEM n x y) (totalEM m x z))
  totalEM-Cartan n m x y z =
    cong (subst (EM ℤ/2) c)
      (S-Cartan X (λ _ → n) (λ _ → m) (λ _ → y) (λ _ → z))
    ∙ sym (substComposite (EM ℤ/2) s c uv)
    ∙ cong (λ r → subst (EM ℤ/2) r uv)
        (isSetℕ _ _ (s ∙ c) (r ∙ Cartan-degree n m))
    ∙ substComposite (EM ℤ/2) r (Cartan-degree n m) uv
    ∙ cong (subst (EM ℤ/2) (Cartan-degree n m))
        (cup-subst (∑RP∞' X (λ _ → n)) (∑RP∞' X (λ _ → m))
          (n +' n) p (m +' m) q r u v)
    where
    X : RP∞' ℓ-zero
    X = EM₁-ℤ/2→RP∞' x
    p : ∑RP∞' X (λ _ → n) ≡ (n +' n)
    p = ∑RP∞'const X n
    q : ∑RP∞' X (λ _ → m) ≡ (m +' m)
    q = ∑RP∞'const X m
    c : ∑RP∞' X (λ _ → n +' m) ≡ ((n +' m) +' (n +' m))
    c = ∑RP∞'const X (n +' m)
    s : (∑RP∞' X (λ _ → n) +' ∑RP∞' X (λ _ → m)) ≡ ∑RP∞' X (λ _ → n +' m)
    s = S-CartanPath X (λ _ → n) (λ _ → m)
    r : (∑RP∞' X (λ _ → n) +' ∑RP∞' X (λ _ → m)) ≡ ((n +' n) +' (m +' m))
    r = cong₂ _+'_ p q
    u : EM ℤ/2 (∑RP∞' X (λ _ → n))
    u = S X (λ _ → n) (λ _ → y)
    v : EM ℤ/2 (∑RP∞' X (λ _ → m))
    v = S X (λ _ → m) (λ _ → z)
    uv : EM ℤ/2 (∑RP∞' X (λ _ → n) +' ∑RP∞' X (λ _ → m))
    uv = ⌣ₖ₂ {n = ∑RP∞' X (λ _ → n)} {m = ∑RP∞' X (λ _ → m)} u v

  substH-β : {W : Type ℓ} (a b : ℕ) (p : a ≡ b) (f : W → EM ℤ/2 a)
    → subst (λ d → H d W) p ∣ f ∣₂ ≡ ∣ (λ w → subst (EM ℤ/2) p (f w)) ∣₂
  substH-β a = J> λ f → transportRefl ∣ f ∣₂
    ∙ cong ∣_∣₂ (funExt (λ w → sym (transportRefl (f w))))

-- Both sides live in H^{2(n+m)}; +' is the library's cup-degree addition.
-- The right-hand product starts in degree 2n+2m and is explicitly transported.
T-Cartan : (n m : ℕ) {W : Type ℓ} (y : H n W) (z : H m W)
  → T (n +' m) (cupH n m y z)
    ≡ subst (λ d → H d (EM ℤ/2 1 × W)) (Cartan-degree n m)
        (cupH (n +' n) (m +' m) (T n y) (T m z))
T-Cartan n m = ST.elim2 (λ _ _ → isSetPathImplicit) λ f g →
  cong ∣_∣₂ (funExt λ xw → totalEM-Cartan n m (fst xw) (f (snd xw)) (g (snd xw)))
  ∙ sym (substH-β ((n +' n) +' (m +' m)) ((n +' m) +' (n +' m))
      (Cartan-degree n m)
      (λ xw → ⌣ₖ₂ {n = n +' n} {m = m +' m}
        (totalEM n (fst xw) (f (snd xw))) (totalEM m (fst xw) (g (snd xw)))))
