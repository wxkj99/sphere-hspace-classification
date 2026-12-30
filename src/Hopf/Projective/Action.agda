{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Action where

open import Hopf.Projective.Base
open import Cubical.Foundations.GroupoidLaws
open import Hopf.PrimaryFiber

module At (j m : ℕ) where
  private inc = include j m

  act : K m → F j m → F j m
  act x (y , q) = y , q ∙ axis j m x

  act-zero : ∀ a → act (O m) a ≡ a
  act-zero (y , q) = cong (y ,_)
    (cong (q ∙_) (cong (cong inc) (EM→ΩEM+1-0ₖ m)) ∙ sym (rUnit q))

  private
    cancel : ∀ {A : Type} {x y z : A} (p : x ≡ y) (q : x ≡ z) → p ∙ sym p ∙ q ≡ q
    cancel p q = assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  module Section {Z : Type} (f : Z → K m) (r : Z → K (suc m))
      (H₀ : ∀ z → primary j m (f z) ≡ inc (r z)) where

    attach : ∀ z → r z ≡ O (suc m) → F j m
    attach z q = f z , H₀ z ∙ cong inc q

    opaque
      move : ∀ {a b} (t : a ≡ b) (p : r a ≡ O (suc m)) (q : r b ≡ O (suc m)) x
        → sym p ∙ cong r t ∙ q ≡ Iso.fun (enc m) x
        → act x (attach a p) ≡ attach b q
      move {a} t p q x e = cong (f a ,_)
        (sym (assoc (H₀ a) _ _) ∙ cong (H₀ a ∙_) (sym (cong-∙ inc p _)))
        ∙ cong (attach a) (cong (p ∙_) (sym e) ∙ cancel p _)
        ∙ J (λ b t → ∀ q → attach a (cong r t ∙ q) ≡ attach b q)
            (λ u → cong (attach a) (sym (lUnit u))) t q
