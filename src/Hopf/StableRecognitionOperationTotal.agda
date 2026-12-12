{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionOperationTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-assoc; +-comm)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import LW.CohBase using (H)
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.GeometricAdemExpansion using (square; square-zero)
open import Hopf.StableRecognitionIndices using (rawWord; Weight)
import Hopf.AdemPresentation as Algebra
import Hopf.RawCompatibility as Raw
import Hopf.StableRecognitionCohomologyTotal as Total

module On (X : Type) where
  open Total.On X

  apply : ℕ → Total → Total
  apply r = DS.DS-Rec-Set.f ℕ (λ n → H n X) str Total setTotal z
    (λ n x → embed (square n r x)) _⊞_ add-assoc add-unit add-comm
    (λ n → cong embed (square-zero n r) ∙ embed-zero (n + r))
    (λ n x y → DS.base-add (n + r) (square n r x) (square n r y)
      ∙ cong embed (sym (Raw.additive n (Algebra.sq r) x y)))

  unit : ∀ x → apply 0 x ≡ x
  unit = DS.DS-Ind-Prop.f ℕ (λ n → H n X) str
    (λ x → apply 0 x ≡ x) (λ _ → setTotal _ _) refl
    (λ n x → sym (embed-cast (+-zero n) (square n 0 x)) ∙ cong embed (sq-unit n x))
    (λ p q → cong₂ _⊞_ p q)

  word : List ℕ → Total → Total
  word [] x = x
  word (a ∷ w) x = apply a (word w x)

  word-zero : ∀ w → word w z ≡ z
  word-zero [] = refl
  word-zero (a ∷ w) = cong (apply a) (word-zero w)

  word-add : ∀ w x y → word w (x ⊞ y) ≡ word w x ⊞ word w y
  word-add [] x y = refl
  word-add (a ∷ w) x y = cong (apply a) (word-add w x y)

  on-word : ∀ m w (x : H m X) → embed (Raw.eval m (rawWord w) x) ≡ word w (embed x)
  on-word m [] x = unit (embed x)
  on-word m (a ∷ w) x = embed-cast
    (sym (+-assoc m (Weight w) a) ∙ cong (m +_) (+-comm (Weight w) a))
    (square (m + Weight w) a (Raw.eval m (rawWord w) x))
    ∙ cong (apply a) (on-word m w x)

  raw-cast : ∀ m {r s} (p : r ≡ s) (a : Algebra.Raw r) (x : H m X)
    → embed (Raw.eval m (subst Algebra.Raw p a) x) ≡ embed (Raw.eval m a x)
  raw-cast m p a x i = embed (Raw.eval m (subst-filler Algebra.Raw p a (~ i)) x)
