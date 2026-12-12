{-# OPTIONS --safe #-}
module Hopf.SquareTwoAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm)
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.SquareOneDerivative using (tag; cast; untag; plus; plus-tag; module Descent)
open import Hopf.SquareOneAdem using (ademD)
open Descent ademD using (derivative)
import Hopf.SquareTwoCoefficient as B
open import Hopf.SquareTwoSeries using (Series; Xi2; r; s; D; r-at; s-at)
open Space Hopf.SquareTwoSeries.space using (_⊞_)

private
  oneR : ∀ {n} (a : Op n) → tag (a *A Sq 0) ≡ tag a
  oneR {n} a = sym (cast (+-zero n) (a *A Sq 0)) ∙ cong tag
    (Q.elimProp {P = λ a → subst Op (+-zero n) (a *A Sq 0) ≡ a} (λ _ → Q.squash/ _ _) (λ a →
      substCommSlice Raw Op (λ _ a → Q.[ a ]) (+-zero n) (mul a (sq 0)) ∙ Q.eq/ _ _ (unitR a)) a)
  zeros3 : ∀ n → (zeroOp {n} +A zeroOp) +A zeroOp ≡ zeroOp
  zeros3 n = cong (_+A zeroOp) (Space.unit (opSpace n) zeroOp) ∙ Space.unit (opSpace n) zeroOp

module Build (assoc : B.Associative) (rows : B.Adem) where
  module C = B.Descend assoc rows
  E : Series → Series
  E f n = C.coefficient (f (suc (suc (suc n))))

  right-one : ∀ f → E (r f) ≡ r (E f) ⊞ D (D f)
  right-one f = funExt go
    where
    go : ∀ n → E (r f) n ≡ r (E f) n +A D (D f) n
    go zero = untag (C.coefficient-cast (+-comm 2 1) (f 2 *A Sq 1)
      ∙ cong tag (C.coefficient-product 2 1 (f 2) (Sq 1)
        ∙ Space.runit (opSpace 0) (zeroOp +A B.cross 2 1 (f 2) (Sq 1))
        ∙ Space.unit (opSpace 0) (B.cross 2 1 (f 2) (Sq 1)))
      ∙ cast (B.cross-grade 0 0) (D (D f) 0 *A Sq 0) ∙ oneR (D (D f) 0)
      ∙ cong tag (sym (Space.unit (opSpace 0) (D (D f) 0))))
    go (suc n) = untag (C.coefficient-cast (+-comm (suc (suc (suc n))) 1) (f (suc (suc (suc n))) *A Sq 1)
      ∙ cong tag (C.coefficient-product (suc (suc (suc n))) 1 (f (suc (suc (suc n)))) (Sq 1)
        ∙ Space.runit (opSpace (n + 1)) (E f n *A Sq 1 +A B.cross (suc (suc (suc n))) 1 (f (suc (suc (suc n)))) (Sq 1)))
      ∙ sym (plus-tag (E f n *A Sq 1) (B.cross (suc (suc (suc n))) 1 (f (suc (suc (suc n)))) (Sq 1)))
      ∙ cong₂ plus (sym (r-at (E f) n))
        (cast (B.cross-grade (suc n) 0) (D (D f) (suc n) *A Sq 0) ∙ oneR (D (D f) (suc n)))
      ∙ plus-tag (r (E f) (suc n)) (D (D f) (suc n)))

  right-two : ∀ f → E (s f) ≡ s (E f) ⊞ r (D (D f))
  right-two f = funExt go
    where
    go : ∀ n → E (s f) n ≡ s (E f) n +A r (D (D f)) n
    go zero = untag (C.coefficient-cast (+-comm 1 2) (f 1 *A Sq 2)
      ∙ cong tag (C.coefficient-product 1 2 (f 1) (Sq 2) ∙ zeros3 0)
      ∙ cong tag (sym (Space.unit (opSpace 0) zeroOp)))
    go (suc zero) = untag (C.coefficient-cast (+-comm 2 2) (f 2 *A Sq 2)
      ∙ cong tag (C.coefficient-product 2 2 (f 2) (Sq 2)
        ∙ Space.runit (opSpace 1) (zeroOp +A B.cross 2 2 (f 2) (Sq 2))
        ∙ Space.unit (opSpace 1) (B.cross 2 2 (f 2) (Sq 2)))
      ∙ cast (B.cross-grade 0 1) (D (D f) 0 *A Sq 1) ∙ sym (r-at (D (D f)) 0)
      ∙ cong tag (sym (Space.unit (opSpace 1) (r (D (D f)) 1))))
    go (suc (suc n)) = untag (C.coefficient-cast (+-comm (suc (suc (suc n))) 2) (f (suc (suc (suc n))) *A Sq 2)
      ∙ cong tag (C.coefficient-product (suc (suc (suc n))) 2 (f (suc (suc (suc n)))) (Sq 2)
        ∙ Space.runit (opSpace (n + 2)) (E f n *A Sq 2 +A B.cross (suc (suc (suc n))) 2 (f (suc (suc (suc n)))) (Sq 2)))
      ∙ sym (plus-tag (E f n *A Sq 2) (B.cross (suc (suc (suc n))) 2 (f (suc (suc (suc n)))) (Sq 2)))
      ∙ cong₂ plus (sym (s-at (E f) n))
        (cast (B.cross-grade (suc n) 1) (D (D f) (suc n) *A Sq 1) ∙ sym (r-at (D (D f)) (suc n)))
      ∙ plus-tag (s (E f) (suc (suc n))) (r (D (D f)) (suc (suc n))))

  action : Xi2
  action = record { coefficient = E ; right-one = right-one ; right-two = right-two }
