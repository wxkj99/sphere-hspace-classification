{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialReindexCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Vec.Base using (Vec)
open import Cubical.Data.Bool using (Bool; false; _⊕_; isSetBool)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialReindex as Reindex

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

module At (N M : ℕ) (code : Vec ℕ N → Vec ℕ M) where
  module P = Polynomial.At N
  module Q = Polynomial.At M
  module A = Coefficients.At N
  module B = Coefficients.At M
  module L = Reindex.Linear N M code

  opaque
    read-map : (f : Q.Mon → Bool) (p : P.P) → B.read f (L.map p) ≡ A.read (λ rs → f (code rs)) p
    read-map f = DS.DS-Ind-Prop.f P.Mon (λ _ → C) (λ _ → str)
      (λ p → B.read f (L.map p) ≡ A.read (λ rs → f (code rs)) p)
      (λ _ → isSetBool _ _) refl (λ rs a → refl) (λ p q → cong₂ _⊕_ p q)

    read-false : ∀ p → A.read (λ _ → false) p ≡ false
    read-false = DS.DS-Ind-Prop.f P.Mon (λ _ → C) (λ _ → str)
      (λ p → A.read (λ _ → false) p ≡ false) (λ _ → isSetBool _ _)
      refl (λ rs → ℤ/2-elim refl refl) (λ p q → cong₂ _⊕_ p q)

  private
    delta-image : (∀ rs ss → code rs ≡ code ss → rs ≡ ss) → ∀ rs ss
      → B.B.delta (code rs) (code ss) ≡ A.B.delta rs ss
    delta-image injective rs ss = choose (A.discrete rs ss)
      where
      choose : Dec (rs ≡ ss) → B.B.delta (code rs) (code ss) ≡ A.B.delta rs ss
      choose (yes same) = B.B.delta-same (code rs) (code ss) (cong code same)
        ∙ sym (A.B.delta-same rs ss same)
      choose (no apart) = B.B.delta-apart (code rs) (code ss) (λ e → apart (injective rs ss e))
        ∙ sym (A.B.delta-apart rs ss apart)

  opaque
    on-image : (∀ rs ss → code rs ≡ code ss → rs ≡ ss) → ∀ p v
      → B.coefficient (L.map p) (code v) ≡ A.coefficient p v
    on-image injective p v = read-map (λ w → B.B.delta w (code v)) p
      ∙ cong (λ f → A.read f p) (funExt λ rs → delta-image injective rs v)

    outside : ∀ p v → (∀ rs → ¬ (code rs ≡ v)) → B.coefficient (L.map p) v ≡ false
    outside p v absent = read-map (λ w → B.B.delta w v) p
      ∙ cong (λ f → A.read f p) (funExt λ rs → B.B.delta-apart (code rs) v (absent rs))
      ∙ read-false p

    injective-map : (∀ rs ss → code rs ≡ code ss → rs ≡ ss) → ∀ p q → L.map p ≡ L.map q → p ≡ q
    injective-map injective p q same = A.separates p q λ v →
      sym (on-image injective p v) ∙ cong (λ r → B.coefficient r (code v)) same ∙ on-image injective q v
