{-# OPTIONS --safe #-}
module Hopf.LowIdeal where

open import Cubical.Foundations.Prelude hiding (empty; I)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as E
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-mono; Power; power?)
open import Hopf.AdemPresentation
open import Hopf.DyadicProducts using (positive-expansion)
import Hopf.ExplicitRightIdeal as R

-- A finite expression in a homogeneous left ideal. Every nonzero leaf is
-- a specified dyadic right factor; left multipliers need not be normalized.
data Terms (Accept : ℕ → Type) : ℕ → Type where
  nil : ∀ {r} → Terms Accept r
  dyadic : (i : ℕ) → Accept i → Terms Accept (pow2 i)
  plus : ∀ {r} → Terms Accept r → Terms Accept r → Terms Accept r
  left : ∀ {i r} → Op i → Terms Accept r → Terms Accept (i + r)

eval : ∀ {A r} → Terms A r → Op r
eval nil = zeroOp
eval (dyadic i _) = Sq (pow2 i)
eval (plus x y) = eval x +A eval y
eval (left a x) = a *A eval x

InIdeal : (Accept : ℕ → Type) → ∀ {r} → Op r → Type
InIdeal A {r} x = PT.∥ Σ[ t ∈ Terms A r ] (eval t ≡ x) ∥₁

private
  unit+ : ∀ {r} (x : Op r) → zeroOp +A x ≡ x
  unit+ = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aUnit a))
  comm+ : ∀ {r} (x y : Op r) → x +A y ≡ y +A x
  comm+ = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ a b → Q.eq/ _ _ (aComm a b))
  assoc+ : ∀ {r} (x y z : Op r) → x +A (y +A z) ≡ (x +A y) +A z
  assoc+ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (aAssoc a b c))
  char₂ : ∀ {r} (x : Op r) → x +A x ≡ zeroOp
  char₂ = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (char2 a))

  rZero : ∀ {i r} (a : Op i) → a *A zeroOp {r} ≡ zeroOp
  rZero {i} {r} a = sym (unit+ x) ∙ cong (_+A x) (sym (char₂ x)) ∙ sym (assoc+ x x x)
    ∙ cong (x +A_) (sym distrib ∙ cong (a *A_) (unit+ zeroOp)) ∙ char₂ x
    where
    x = a *A zeroOp {r}
    distrib : a *A (zeroOp {r} +A zeroOp) ≡ x +A x
    distrib = Q.elimProp {P = λ a → a *A (zeroOp {r} +A zeroOp) ≡ (a *A zeroOp) +A (a *A zeroOp)}
      (λ _ → Q.squash/ _ _) (λ u → Q.eq/ _ _ (distL u nul nul)) a

  -- Every scalar word has value 0 or 1. This handles right factors of
  -- degree zero without assuming an input degree is positive after a cast.
  Scalar : ∀ n → Op n → Type
  Scalar zero x = (x ≡ zeroOp) ⊎ (x ≡ Sq 0)
  Scalar (suc _) _ = Unit

  scalar-nul : ∀ n → Scalar n zeroOp
  scalar-nul zero = inl refl
  scalar-nul (suc _) = tt
  scalar-sq : ∀ n → Scalar n (Sq n)
  scalar-sq zero = inr refl
  scalar-sq (suc _) = tt
  scalar-add : ∀ n (x y : Op n) → Scalar n x → Scalar n y → Scalar n (x +A y)
  scalar-add (suc _) _ _ _ _ = tt
  scalar-add zero x y (inl p) (inl q) = inl (cong₂ _+A_ p q ∙ unit+ _)
  scalar-add zero x y (inl p) (inr q) = inr (cong₂ _+A_ p q ∙ unit+ _)
  scalar-add zero x y (inr p) (inl q) = inr (cong₂ _+A_ p q ∙ comm+ (Sq 0) zeroOp ∙ unit+ (Sq 0))
  scalar-add zero x y (inr p) (inr q) = inl (cong₂ _+A_ p q ∙ char₂ (Sq 0))
  scalar-mul : ∀ i j (x : Op i) (y : Op j) → Scalar i x → Scalar j y → Scalar (i + j) (x *A y)
  scalar-mul (suc _) _ _ _ _ _ = tt
  scalar-mul zero (suc _) _ _ _ _ = tt
  scalar-mul zero zero x y _ (inl q) = inl (cong (x *A_) q ∙ rZero x)
  scalar-mul zero zero x y (inl p) (inr q) = inl (cong₂ _*A_ p q
    ∙ sym (cong Q.[_] (substRefl {B = Raw} (mul (nul {0}) (sq 0)))) ∙ Q.eq/ _ _ (unitR nul))
  scalar-mul zero zero x y (inr p) (inr q) = inr (cong₂ _*A_ p q ∙ Q.eq/ _ _ (unitL (sq 0)))

  scalar : ∀ {n} (w : Raw n) → Scalar n Q.[ w ]
  scalar (nul {n}) = scalar-nul n
  scalar (sq n) = scalar-sq n
  scalar (add {n} x y) = scalar-add n Q.[ x ] Q.[ y ] (scalar x) (scalar y)
  scalar (mul {i} {j} x y) = scalar-mul i j Q.[ x ] Q.[ y ] (scalar x) (scalar y)

scalar₀ : (a : Op 0) → PT.∥ (a ≡ zeroOp) ⊎ (a ≡ Sq 0) ∥₁
scalar₀ = Q.elimProp (λ _ → PT.squash₁) (λ w → PT.∣ scalar w ∣₁)

module Generate (A : ℕ → Type) where
  private
    I : ∀ {r} → Op r → Type
    I = InIdeal A

    addI : ∀ {r} {x y : Op r} → I x → I y → I (x +A y)
    addI = PT.map2 λ { (u , p) (v , q) → plus u v , cong₂ _+A_ p q }

    leftI : ∀ {i r} (a : Op i) {b : Op r} → I b → I (a *A b)
    leftI a = PT.map λ { (u , p) → left a u , cong (a *A_) p }

    zeroI : ∀ {r} → I (zeroOp {r})
    zeroI = PT.∣ nil , refl ∣₁

    castI : ∀ {r n} (p : r ≡ n) (a : Op r) → I a → I (subst Op p a)
    castI {r} = J (λ n p → (a : Op r) → I a → I (subst Op p a))
      (λ a → subst I (sym (substRefl {B = Op} a)))

    -- Use a congruence of grades to pull membership back from the output.
    uncastI : ∀ {r n} (p : r ≡ n) (a : Op r) → I (subst Op p a) → I a
    uncastI {r} = J (λ n p → (a : Op r) → I (subst Op p a) → I a)
      (λ a → subst I (substRefl {B = Op} a))

    rep-cast : ∀ {r n} (p : r ≡ n) (u : Raw r) → Q.[ subst Raw p u ] ≡ subst Op p Q.[ u ]
    rep-cast {r} = J (λ n p → (u : Raw r) → Q.[ subst Raw p u ] ≡ subst Op p Q.[ u ])
      (λ u → cong Q.[_] (substRefl {B = Raw} u) ∙ sym (substRefl {B = Op} Q.[ u ]))

    -- Given the result for square generators, extend by structural induction
    -- on raw terms. Only positive-degree operations are asserted to be in I.
    words : ∀ {r} (w : Raw r) → 0 < r
          → ((n : ℕ) → 0 < n → n ≤ r → I (Sq n)) → I Q.[ w ]
    words nul pos sqs = zeroI
    words (sq r) pos sqs = sqs r pos ≤-refl
    words (add x y) pos sqs = addI (words x pos sqs) (words y pos sqs)
    words (mul {i} {suc b} x y) pos sqs = leftI Q.[ x ]
      (words y zero-<suc (λ n positive small → sqs n positive (≤-trans small ≤SumRight)))
    words (mul {i} {zero} x y) pos sqs with scalar y
    ... | inl p = subst I (sym (cong (Q.[ x ] *A_) p ∙ rZero Q.[ x ])) zeroI
    ... | inr p = uncastI (+-zero i) Q.[ mul x y ] (subst I (sym back) lhs)
      where
      lhs = words x (subst (0 <_) (+-zero i) pos)
        (λ n positive small → sqs n positive (subst (n ≤_) (sym (+-zero i)) small))
      back : subst Op (+-zero i) Q.[ mul x y ] ≡ Q.[ x ]
      back = cong (subst Op (+-zero i)) (cong (Q.[ x ] *A_) p)
        ∙ sym (rep-cast (+-zero i) (mul x (sq 0))) ∙ Q.eq/ _ _ (unitR x)

    accepts : ℕ → Type
    accepts r = (i : ℕ) → pow2 i ≤ r → A i

    use-expansion : ∀ {j n} → accepts n → (e : R.Expansion j n) → I (R.realize e)
    use-expansion allowed R.none = zeroI
    use-expansion allowed (R.term l h p w tail) = addI
      (castI p (w *A Sq (pow2 l)) (leftI w PT.∣ dyadic l (allowed l (subst (pow2 l ≤_) p ≤SumRight)) , refl ∣₁))
      (use-expansion allowed tail)

  generate : ∀ r → 0 < r → ((i : ℕ) → pow2 i ≤ r → A i) → (x : Op r) → InIdeal A x
  generate r positive allowed = Q.elimProp (λ _ → PT.squash₁) λ w → words w positive sqs
    where
    sqs : ∀ n → 0 < n → n ≤ r → I (Sq n)
    sqs n pos le with positive-expansion n pos
    ... | e , path = subst I (sym path) (use-expansion (λ i inside → allowed i (≤-trans inside le)) e)

-- Degree-sensitive right-factor result (no choice of representatives).
positive-square : ∀ r → 0 < r → InIdeal (λ i → pow2 i ≤ r) (Sq r)
positive-square r positive = Generate.generate _ r positive (λ i le → le) (Sq r)

-- Precisely the cutoff needed for L: every nonzero leaf is one of the
-- dyadic squares whose nullhomotopy is part of the definition of F j m.
low-ideal : ∀ j r → 0 < r → r < pow2 (suc j) → (a : Op r) → InIdeal (λ i → i ≤ j) a
low-ideal j r pos limit = Generate.generate _ r pos allowed
  where
  allowed : (i : ℕ) → pow2 i ≤ r → i ≤ j
  allowed i within with splitℕ-≤ i j
  ... | inl h = h
  ... | inr h = E.rec (<-irrefl (<≤-trans limit (≤-trans (pow2-mono h) within)))
