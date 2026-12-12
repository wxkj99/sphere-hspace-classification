{-# OPTIONS --safe #-}
module Hopf.SquareTwoSeries where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-zero; +-comm; +-assoc; isSetℕ)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.RelationGenerationCore using (annihL; annihR)
open import Hopf.SquareOneDerivative using (tag; cast; untag; times; plus; plus-tag; positive; assocT; module Descent)
open import Hopf.SquareOneAdem using (ademD)
import Hopf.SquareTwoContraction as C
import Hopf.HeightInductionAdem
open Descent ademD using (derivative; deriv-prod)

-- All degrees are retained. Lowering an operation is an ordinary
-- endomorphism of this space, so its identities have no saturated indices.
Series : Type
Series = (n : ℕ) → Op n

space : Space
space = record
  { C = Series
  ; z = λ n → zeroOp
  ; _⊞_ = λ f g n → f n +A g n
  ; unit = λ f → funExt λ n → Space.unit (opSpace n) (f n)
  ; comm = λ f g → funExt λ n → Space.comm (opSpace n) (f n) (g n)
  ; assoc = λ f g h → funExt λ n → Space.assoc (opSpace n) (f n) (g n) (h n)
  ; double = λ f → funExt λ n → Space.double (opSpace n) (f n)
  }
open Space space using (_⊞_; z)

r s D : Series → Series
r f zero = zeroOp
r f (suc n) = subst Op (+-comm n 1) (f n *A Sq 1)
s f zero = zeroOp
s f (suc zero) = zeroOp
s f (suc (suc n)) = subst Op (+-comm n 2) (f n *A Sq 2)
D f n = derivative (f (suc n))

r-at : ∀ f n → tag (r f (suc n)) ≡ tag (f n *A Sq 1)
r-at f n = cast (+-comm n 1) (f n *A Sq 1)
s-at : ∀ f n → tag (s f (suc (suc n))) ≡ tag (f n *A Sq 2)
s-at f n = cast (+-comm n 2) (f n *A Sq 2)

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]
  cast+ : ∀ {m n} (p : m ≡ n) (x y : Op m) → subst Op p (x +A y) ≡ subst Op p x +A subst Op p y
  cast+ p x y = fromPathP (λ i → subst-filler Op p x i +A subst-filler Op p y i)
  cast0 : ∀ {m n} (p : m ≡ n) → subst Op p zeroOp ≡ zeroOp
  cast0 p = fromPathP (λ i → zeroOp {p i})
  zeros : ∀ {m n} (p : m ≡ n) → tag (zeroOp {m}) ≡ tag (zeroOp {n})
  zeros p i = p i , zeroOp
  distR′ : ∀ {m n} (x y : Op m) (a : Op n) → (x +A y) *A a ≡ x *A a +A y *A a
  distR′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ x y a → Q.eq/ _ _ (distR x y a)
  oneR : ∀ {n} (x : Op n) → tag (x *A Sq 0) ≡ tag x
  oneR {n} x = sym (cast (+-zero n) (x *A Sq 0)) ∙ cong tag
    (Q.elimProp {P = λ x → subst Op (+-zero n) (x *A Sq 0) ≡ x} (λ _ → Q.squash/ _ _) (λ a →
      substCommSlice Raw Op (λ _ → rep) (+-zero n) (mul a (sq 0)) ∙ Q.eq/ _ _ (unitR a)) x)
  dcast : ∀ {m n} (p : m ≡ n) (x : Op m) → tag (derivative (subst Op p x)) ≡ tag (derivative x)
  dcast p x = sym (cong tag (substCommSlice Op (λ n → Op (predℕ n)) (λ _ → derivative) p x))
    ∙ cast (cong predℕ p) (derivative x)
  d+ : ∀ {n} (x y : Op n) → derivative (x +A y) ≡ derivative x +A derivative y
  d+ = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)

r+ : ∀ f g → r (f ⊞ g) ≡ r f ⊞ r g
r+ f g = funExt go
  where
  go : ∀ n → r (f ⊞ g) n ≡ r f n +A r g n
  go zero = sym (Space.unit (opSpace 0) zeroOp)
  go (suc n) = cong (subst Op (+-comm n 1)) (distR′ (f n) (g n) (Sq 1)) ∙ cast+ (+-comm n 1) (f n *A Sq 1) (g n *A Sq 1)
s+ : ∀ f g → s (f ⊞ g) ≡ s f ⊞ s g
s+ f g = funExt go
  where
  go : ∀ n → s (f ⊞ g) n ≡ s f n +A s g n
  go zero = sym (Space.unit (opSpace 0) zeroOp)
  go (suc zero) = sym (Space.unit (opSpace 1) zeroOp)
  go (suc (suc n)) = cong (subst Op (+-comm n 2)) (distR′ (f n) (g n) (Sq 2)) ∙ cast+ (+-comm n 2) (f n *A Sq 2) (g n *A Sq 2)
D+ : ∀ f g → D (f ⊞ g) ≡ D f ⊞ D g
D+ f g = funExt λ n → d+ (f (suc n)) (g (suc n))

Dr : ∀ f → D (r f) ≡ r (D f) ⊞ f
Dr f = funExt go
  where
  go : ∀ n → D (r f) n ≡ r (D f) n +A f n
  go zero = untag (dcast (+-comm 0 1) (f 0 *A Sq 1)
    ∙ cong tag (deriv-prod 0 1 (f 0) (Sq 1)) ∙ oneR (f 0)
    ∙ cong tag (sym (Space.unit (opSpace 0) (f 0))))
  go (suc n) = untag (dcast (+-comm (suc n) 1) (f (suc n) *A Sq 1)
    ∙ cong tag (deriv-prod (suc n) 1 (f (suc n)) (Sq 1))
    ∙ positive n 0 (f (suc n)) (D f n) (Sq 1) (Sq 0)
    ∙ cong₂ plus (sym (r-at (D f) n)) (oneR (f (suc n)))
    ∙ plus-tag (r (D f) (suc n)) (f (suc n)))

Ds : ∀ f → D (s f) ≡ s (D f) ⊞ r f
Ds f = funExt go
  where
  go : ∀ n → D (s f) n ≡ s (D f) n +A r f n
  go zero = sym (Space.unit (opSpace 0) zeroOp)
  go (suc zero) = untag (dcast (+-comm 0 2) (f 0 *A Sq 2)
    ∙ cong tag (deriv-prod 0 2 (f 0) (Sq 2)) ∙ sym (r-at f 0)
    ∙ cong tag (sym (Space.unit (opSpace 1) (r f 1))))
  go (suc (suc n)) = untag (dcast (+-comm (suc n) 2) (f (suc n) *A Sq 2)
    ∙ cong tag (deriv-prod (suc n) 2 (f (suc n)) (Sq 2))
    ∙ positive n 1 (f (suc n)) (D f n) (Sq 2) (Sq 1)
    ∙ cong₂ plus (sym (s-at (D f) n)) (sym (r-at f (suc n)))
    ∙ plus-tag (s (D f) (suc (suc n))) (r f (suc (suc n))))

private
  r-gone : ∀ f n → f n ≡ zeroOp → r f (suc n) ≡ zeroOp
  r-gone f n p = cong (subst Op (+-comm n 1)) (cong (_*A Sq 1) p ∙ annihL {n} (Sq 1)) ∙ cast0 (+-comm n 1)
  s-gone : ∀ f n → f n ≡ zeroOp → s f (suc (suc n)) ≡ zeroOp
  s-gone f n p = cong (subst Op (+-comm n 2)) (cong (_*A Sq 2) p ∙ annihL {n} (Sq 2)) ∙ cast0 (+-comm n 2)
  sq11 : Sq 1 *A Sq 1 ≡ zeroOp
  sq11 = Hopf.SquareOneAdem.extended 1 1 (≤-suc ≤-refl) ∙ Space.unit (opSpace 2) zeroOp
  sq12 : Sq 1 *A Sq 2 ≡ Sq 3
  sq12 = Hopf.HeightInductionAdem.sq1-row 2 (≤-suc (≤-suc ≤-refl)) refl
  sq22 : Sq 2 *A Sq 2 ≡ (Sq 1 *A Sq 2) *A Sq 1
  sq22 = untag (cong tag (Hopf.SquareOneAdem.extended 2 2 (≤-suc (≤-suc ≤-refl)))
    ∙ cong tag (cong (_+A zeroOp) (Space.unit (opSpace 4) (Hopf.SquareOneAdem.atom 4 1))
      ∙ Space.runit (opSpace 4) (Hopf.SquareOneAdem.atom 4 1))
    ∙ Hopf.SquareOneAdem.atom-at 4 1 3 refl
    ∙ cong (λ x → tag (x *A Sq 1)) (sym sq12))

r² : ∀ f → r (r f) ≡ z
r² f = funExt go
  where
  go : ∀ n → r (r f) n ≡ zeroOp
  go zero = refl
  go (suc zero) = r-gone (r f) 0 refl
  go (suc (suc n)) = untag (r-at (r f) (suc n)
    ∙ cong (λ t → times t (tag (Sq 1))) (r-at f n)
    ∙ sym (assocT (f n) (Sq 1) (Sq 1))
    ∙ cong (λ t → tag (f n *A t)) sq11 ∙ cong tag (annihR {r = 2} (f n)) ∙ zeros (+-comm n 2))

s² : ∀ f → s (s f) ≡ r (s (r f))
s² f = funExt go
  where
  go : ∀ n → s (s f) n ≡ r (s (r f)) n
  go zero = refl
  go (suc zero) = sym (r-gone (s (r f)) 0 refl)
  go (suc (suc zero)) = s-gone (s f) 0 refl ∙ sym (r-gone (s (r f)) 1 refl)
  go (suc (suc (suc zero))) = s-gone (s f) 1 refl ∙ sym (r-gone (s (r f)) 2 (s-gone (r f) 0 refl))
  go (suc (suc (suc (suc n)))) = untag (left ∙ sym right)
    where
    end = tag (((f n *A Sq 1) *A Sq 2) *A Sq 1)
    left : tag (s (s f) (suc (suc (suc (suc n))))) ≡ end
    left = s-at (s f) (suc (suc n)) ∙ cong (λ t → times t (tag (Sq 2))) (s-at f n)
      ∙ sym (assocT (f n) (Sq 2) (Sq 2)) ∙ cong (λ t → tag (f n *A t)) sq22
      ∙ assocT (f n) (Sq 1 *A Sq 2) (Sq 1)
      ∙ cong (λ t → times t (tag (Sq 1))) (assocT (f n) (Sq 1) (Sq 2))
    right : tag (r (s (r f)) (suc (suc (suc (suc n))))) ≡ end
    right = r-at (s (r f)) (suc (suc (suc n)))
      ∙ cong (λ t → times t (tag (Sq 1))) (s-at (r f) (suc n)
        ∙ cong (λ t → times t (tag (Sq 2))) (r-at f n))

-- E's two product rules are deliberately separate from the finished
-- contraction and the instantiated Sq¹/Sq²/D rules above.
record Xi2 : Type where
  field
    coefficient : Series → Series
    right-one : ∀ f → coefficient (r f) ≡ r (coefficient f) ⊞ D (D f)
    right-two : ∀ f → coefficient (s f) ≡ s (coefficient f) ⊞ r (D (D f))

rules : Xi2 → C.Rules space
rules e = record
  { r = r ; s = s ; D = D ; E = Xi2.coefficient e
  ; r+ = r+ ; s+ = s+ ; D+ = D+
  ; r² = r² ; s² = s² ; Dr = Dr ; Ds = Ds
  ; Er = Xi2.right-one e ; Es = Xi2.right-two e
  }
