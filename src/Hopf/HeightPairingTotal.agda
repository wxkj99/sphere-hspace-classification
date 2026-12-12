{-# OPTIONS --safe #-}
module Hopf.HeightPairingTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ; isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; isSetBool; ⊕-assoc; ⊕-comm; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2-positive)
open import Hopf.HeightInductionPairing
import Hopf.HeightInductionSupport as Support
import Hopf.HeightInductionAction as Action
import Hopf.SquareTwoTotal as T
open T using (Total; embed; _⊞_; _⋆_)

module Certified (j : ℕ) (cert : Support.Height.FiniteAdem j) where
  module A = Action.Certified j cert
  module H = Support.Height j
  module RawAction = At j
  open RawAction using (h; h₂; h₃)

  action : Total → V → V
  action = DS.DS-Rec-Set.f ℕ Op T.str (V → V)
    (isSetΠ (λ _ → isSetΠ (λ _ → isSetBool))) (λ _ → zv)
    (λ _ → A.action) (λ f g v → f v +v g v)
    (λ f g k → funExt λ v → funExt λ l → ⊕-assoc (f v l) (g v l) (k v l))
    (λ f → funExt λ v → funExt λ l → ⊕-identityʳ (f v l))
    (λ f g → funExt λ v → funExt λ l → ⊕-comm (f v l) (g v l))
    (λ _ → refl) (λ _ a b → sym (funExt (A.action-add a b)))

  entry : Total → Cell → Cell → Bool
  entry x k l = action x (basis k) l

  opaque
    action-mul : ∀ x y v → action (x ⋆ y) v ≡ action x (action y v)
    action-mul = DS.DS-Ind-Prop.f ℕ Op T.str
      (λ x → ∀ y v → action (x ⋆ y) v ≡ action x (action y v))
      (λ _ → isPropΠ λ _ → isPropΠ λ _ → isSetΠ (λ _ → isSetBool) _ _)
      (λ _ _ → refl)
      (λ n a → DS.DS-Ind-Prop.f ℕ Op T.str
        (λ y → ∀ v → action (embed a ⋆ y) v ≡ A.action a (action y v))
        (λ _ → isPropΠ λ _ → isSetΠ (λ _ → isSetBool) _ _)
        (λ _ → sym (A.action-zero a))
        (λ m b → A.action-mul a b)
        (λ {x} {y} px py v → cong (λ z → action z v) (T.M.prodDistR+ (embed a) x y)
          ∙ cong₂ _+v_ (px v) (py v) ∙ sym (A.action-linear a (action x v) (action y v))))
      (λ {x} {y} px py z v → cong (λ w → action w v) (T.M.prodDistL+ x y z)
        ∙ cong₂ _+v_ (px z v) (py z v))

  op-columns : ∀ {n} (x : Op n) v → A.action x v ≡ extend (λ k → A.action x (basis k)) v
  op-columns = Q.elimProp (λ _ → isPropΠ λ _ → isSetΠ (λ _ → isSetBool) _ _)
    RawAction.columns

  product-cuts : ∀ {a b} (x : Op a) (y : Op b) k l
    → A.entry (x *A y) k l ≡ extend (λ t → A.action x (basis t)) (A.action y (basis k)) l
  product-cuts x y k l = cong (λ v → v l)
    (A.action-mul x y (basis k) ∙ op-columns x (A.action y (basis k)))

  opaque
    low-from-zero : ∀ {n} → 0 < n → n < h → (x : Op n) → A.action x (basis oo) ≡ zv
    low-from-zero {n} positive below x = funExt fields
      where
      off : ∀ k → h ≤ H.weight k → A.entry x oo k ≡ false
      off k high = A.entry-off x oo k (λ p → <-irrefl
        (≤<-trans high (subst (_< h) (sym (p ∙ +-zero n)) below)))
      fields : ∀ k → A.entry x oo k ≡ false
      fields oo = A.entry-off x oo oo
        (λ p → ¬-<-zero (subst (0 <_) (sym (p ∙ +-zero n)) positive))
      fields xo = off xo ≤-refl
      fields oi = off oi ≤-refl
      fields xi = off xi ≤SumLeft
      fields ot = off ot ≤SumLeft
      fields xt = off xt (≤-trans ≤SumLeft (≤SumLeft {n = h₂} {k = h₂}))

    product-low-right : ∀ {a b} → 0 < b → b < h → (x : Op a) (y : Op b) (k : Cell)
      → A.entry (x *A y) oo k ≡ false
    product-low-right positive below x y k = cong (λ v → v k)
      (A.action-mul x y (basis oo) ∙ cong (A.action x) (low-from-zero positive below y)
        ∙ A.action-zero x)

    first-decomposable : ∀ {a b} → 0 < a → 0 < b → a + b ≡ h
      → (x : Op a) (y : Op b) → A.entry (x *A y) oo xo ≡ false
    first-decomposable {a} {b} posA posB balanced x y = product-low-right posB
      (subst (b <_) balanced (<-+ʳ posA)) x y xo

    below-second : ∀ {n} → 0 < n → n < h₂ → ¬ (n ≡ h)
      → (x : Op n) → A.action x (basis oo) ≡ zv
    below-second {n} positive below apart x = funExt fields
      where
      above : ∀ k → h₂ ≤ H.weight k → A.entry x oo k ≡ false
      above k high = A.entry-off x oo k (λ p → <-irrefl
        (≤<-trans high (subst (_< h₂) (sym (p ∙ +-zero n)) below)))
      at-h : ∀ k → H.weight k ≡ h → A.entry x oo k ≡ false
      at-h k same = A.entry-off x oo k (λ p → apart (sym (p ∙ +-zero n) ∙ same))
      fields : ∀ k → A.entry x oo k ≡ false
      fields oo = A.entry-off x oo oo
        (λ p → ¬-<-zero (subst (0 <_) (sym (p ∙ +-zero n)) positive))
      fields xo = at-h xo refl
      fields oi = at-h oi refl
      fields xi = above xi ≤-refl
      fields ot = above ot (≤SumRight {n = h₂} {k = h})
      fields xt = above xt ≤SumLeft

    product-off-first : ∀ {a b} → 0 < b → b < h₂ → ¬ (b ≡ h)
      → (x : Op a) (y : Op b) (k : Cell) → A.entry (x *A y) oo k ≡ false
    product-off-first positive below apart x y k = cong (λ v → v k)
      (A.action-mul x y (basis oo) ∙ cong (A.action x) (below-second positive below apart y)
        ∙ A.action-zero x)
