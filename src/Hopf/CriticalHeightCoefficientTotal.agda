{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightCoefficientTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-assoc; +-comm; discreteℕ)
open import Cubical.Algebra.AbGroup using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DP
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.AdemPresentation using (Op; Sq; zeroOp; _+A_; _*A_)
open import Hopf.ActionLaws using (plusH; zeroH; act-zero; act-add; act-mul)
open import Hopf.BarLinearity using (act-plus)
open import Hopf.ZerothSquare using (sq-unit)
import Hopf.PrimaryFiber as S
import Hopf.SquareTwoTotal as A

-- This direct sum is used only for arithmetic bookkeeping. The final
-- comparison is reflected into its original homogeneous cohomology group.
module On (X : Type) where
  str : ∀ n → AbGroupStr (S.H n X)
  str n = Coh.coHomGr n ℤ/2 X .snd

  Total : Type
  Total = DS.⊕HIT ℕ (λ n → S.H n X) str
  z : Total
  z = DS.neutral
  _⊞_ : Total → Total → Total
  _⊞_ = DS._add_
  infixl 6 _⊞_
  embed : ∀ {n} → S.H n X → Total
  embed {n} = DS.base n
  embed-zero : ∀ n → embed (zeroH n) ≡ z
  embed-zero = DS.base-neutral
  embed-add : ∀ n (x y : S.H n X) → embed (plusH n x y) ≡ embed x ⊞ embed y
  embed-add n x y = sym (DS.base-add n x y)
  embed-cast : ∀ {n m} (p : n ≡ m) (x : S.H n X)
    → embed (subst (λ n → S.H n X) p x) ≡ embed x
  embed-cast p x i = embed (subst-filler (λ n → S.H n X) p x (~ i))
  injective : ∀ {n} {x y : S.H n X} → embed x ≡ embed y → x ≡ y
  injective = DP.DecIndec-BaseProperties.base-inj ℕ discreteℕ (λ n → S.H n X) str

  unit : ∀ x → z ⊞ x ≡ x
  unit x = DS.addComm z x ∙ DS.addRid x
  runit : ∀ x → x ⊞ z ≡ x
  runit = DS.addRid
  shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
  shuffle a b c d = sym (DS.addAssoc a b (c ⊞ d))
    ∙ cong (a ⊞_) (DS.addAssoc b c d ∙ cong (_⊞ d) (DS.addComm b c) ∙ sym (DS.addAssoc c b d))
    ∙ DS.addAssoc a c (b ⊞ d)

  apply : ∀ {d} → Op d → Total → Total
  apply {d} a = DS.DS-Rec-Set.f ℕ (λ n → S.H n X) str Total DS.trunc z
    (λ n x → embed (S.act n d a x)) _⊞_ DS.addAssoc DS.addRid DS.addComm
    (λ n → cong embed (act-zero n d a) ∙ embed-zero (n + d))
    (λ n x y → DS.base-add (n + d) (S.act n d a x) (S.act n d a y)
      ∙ cong embed (sym (act-plus n d a x y)))

  apply-cast : ∀ {d e} (p : d ≡ e) (a : Op d) (v : Total)
    → apply (subst Op p a) v ≡ apply a v
  apply-cast p a v i = apply (subst-filler Op p a (~ i)) v

  opaque
    apply-product : ∀ {d e} (a : Op d) (b : Op e) (v : Total)
      → apply (a *A b) v ≡ apply a (apply b v)
    apply-product {d} {e} a b = DS.DS-Ind-Prop.f ℕ (λ n → S.H n X) str
      (λ v → apply (a *A b) v ≡ apply a (apply b v)) (λ _ → DS.trunc _ _) refl
      (λ n x → cong embed (act-mul n d e a b x)
        ∙ embed-cast (sym (+-assoc n e d) ∙ cong (n +_) (+-comm e d))
          (S.act (n + e) d a (S.act n e b x)))
      (λ p q → cong₂ _⊞_ p q)

  opaque
    apply-unit : ∀ v → apply (Sq 0) v ≡ v
    apply-unit = DS.DS-Ind-Prop.f ℕ (λ n → S.H n X) str
      (λ v → apply (Sq 0) v ≡ v) (λ _ → DS.trunc _ _) refl
      (λ n x → sym (embed-cast (+-zero n) (S.act n 0 (Sq 0) x)) ∙ cong embed (sq-unit n x))
      (λ p q → cong₂ _⊞_ p q)

  -- Evaluate the whole direct sum of operations on one fixed actual
  -- class. In particular this sends the algebraic zero to the true zero.
  evaluate : ∀ n → S.H n X → A.Total → Total
  evaluate n x = DS.DS-Rec-Set.f ℕ Op A.str Total DS.trunc z
    (λ d a → embed (S.act n d a x)) _⊞_ DS.addAssoc DS.addRid DS.addComm
    (λ d → embed-zero (n + d))
    (λ d a b → DS.base-add (n + d) (S.act n d a x) (S.act n d b x)
      ∙ cong embed (sym (act-add n d a b x)))

  opaque
    evaluate-product : ∀ n (x : S.H n X) {d} (a : Op d) (v : A.Total)
      → evaluate n x (A.embed a A.⋆ v) ≡ apply a (evaluate n x v)
    evaluate-product n x a = DS.DS-Ind-Prop.f ℕ Op A.str
      (λ v → evaluate n x (A.embed a A.⋆ v) ≡ apply a (evaluate n x v))
      (λ _ → DS.trunc _ _) refl
      (λ d b → apply-product a b (embed x))
      (λ p q → cong₂ _⊞_ p q)

  evaluate-unit : ∀ n (x : S.H n X) → evaluate n x (A.embed (Sq 0)) ≡ embed x
  evaluate-unit n x = apply-unit (embed x)
