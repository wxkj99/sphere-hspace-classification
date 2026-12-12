{-# OPTIONS --safe --lossy-unification #-}
module Hopf.MilnorZetaProfileTaylor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Nat using (ℕ; zero; suc; inj-m+; +-comm)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; lookup; head; tail)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialTaylor as Taylor
import Hopf.MilnorPolynomialReindexCoefficients as Coefficients
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialSubstitution as Evaluation

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

module At (N : ℕ) where
  open Taylor.At N public
  module G = Generators.At N
  module Prod = Evaluation.Product P.ring
  open Exponentiation P.ring

  cast : ∀ {h p q} → p ≡ q → Taylor h p → Taylor h q
  value (cast e t) = value t
  remainder (cast e t) = remainder t
  expands (cast e t) = sym e ∙ expands t

  lower-threshold : ∀ {h k p} → h ≤ k → Taylor k p → Taylor h p
  value (lower-threshold small t) = value t
  remainder (lower-threshold (d , e) t) = shift d (remainder t)
  expands (lower-threshold {h} (d , e) t) = expands t
    ∙ cong (embed (value t) R.+_)
      (cong (λ k → shift k (remainder t)) (sym (+-comm h d ∙ e))
        ∙ sym (shift-compose h d (remainder t)))

  private
    shifted-injective : ∀ h (rs ss : Vec ℕ (suc N)) → shifted h rs ≡ shifted h ss → rs ≡ ss
    shifted-injective h (k ∷ rs) (l ∷ ss) same = cong₂ _∷_
      (inj-m+ (cong head same)) (cong tail same)

    cancel-left : ∀ a b c → a R.+ b ≡ a R.+ c → b ≡ c
    cancel-left a b c e = sym (remove b) ∙ cong (R.- a R.+_) e ∙ remove c
      where
      remove : ∀ x → R.- a R.+ (a R.+ x) ≡ x
      remove x = R.+Assoc (R.- a) a x ∙ cong (R._+ x) (R.+InvL a) ∙ R.+IdL x

  opaque
    shift-injective : ∀ h p q → shift h p ≡ shift h q → p ≡ q
    shift-injective h = Coefficients.At.injective-map (suc N) (suc N) (shifted h) (shifted-injective h)

    value-unique : ∀ {h p} → 0 < h → (t u : Taylor h p) → value t ≡ value u
    value-unique positive t u = sym (constant-value positive t) ∙ constant-value positive u

    remainder-unique : ∀ {h p} → 0 < h → (t u : Taylor h p) → remainder t ≡ remainder u
    remainder-unique {h} positive t u = shift-injective h (remainder t) (remainder u)
      (cancel-left (embed (value t)) (shift h (remainder t)) (shift h (remainder u))
        (sym (expands t) ∙ expands u
          ∙ cong (λ v → embed v R.+ shift h (remainder u)) (sym (value-unique positive t u))))

    unique : ∀ {h p} → 0 < h → isProp (Taylor h p)
    value (unique positive t u i) = value-unique positive t u i
    remainder (unique positive t u i) = remainder-unique positive t u i
    expands (unique {h} {p} positive t u i) = isProp→PathP
      (λ k → R.is-set p (embed (value-unique positive t u k)
        R.+ shift h (remainder-unique positive t u k))) (expands t) (expands u) i

  -- The source is the actual finite DS polynomial ring.  A generator
  -- expansion extends to every polynomial because Taylor data at a
  -- positive threshold are unique, so DS induction has a proposition
  -- as its target.  The constant coefficient is retained explicitly.
  module Extend (h : ℕ) (positive : 0 < h)
    (f : CommRingHom P.ring T.ring) (g : CommRingHom P.ring P.ring) where
    F = fst f
    V = fst g

    Good : P.P → Type
    Good p = Σ[ t ∈ Taylor h (F p) ] (value t ≡ V p)

    good-prop : ∀ p → isProp (Good p)
    good-prop p = isPropΣ (unique positive) (λ t → P.setP _ _)

    change : ∀ {p q} → p ≡ q → Good p → Good q
    change e (t , v) = cast (cong F e) t , v ∙ cong V e

    neutral : Good P.z
    neutral = cast (sym (IsCommRingHom.pres0 (snd f))) (of-constant h P.z)
      , sym (IsCommRingHom.pres0 (snd g))

    unit : Good P.one
    unit = cast (sym (IsCommRingHom.pres1 (snd f))) (of-constant h P.one)
      , sym (IsCommRingHom.pres1 (snd g))

    add : ∀ p q → Good p → Good q → Good (p P.⊞ q)
    add p q (t , a) (u , b) = cast (sym (IsCommRingHom.pres+ (snd f) p q)) (plus t u)
      , cong₂ P._⊞_ a b ∙ sym (IsCommRingHom.pres+ (snd g) p q)

    multiply : ∀ p q → Good p → Good q → Good (p P.⊗ q)
    multiply p q (t , a) (u , b) = cast (sym (IsCommRingHom.pres· (snd f) p q)) (times t u)
      , cong₂ P._⊗_ a b ∙ sym (IsCommRingHom.pres· (snd g) p q)

    power : ∀ r p → Good p → Good (p ^ r)
    power zero p t = unit
    power (suc r) p t = multiply p (p ^ r) t (power r p t)

    product : ∀ {n} (xs : Vec P.P n) (rs : Vec ℕ n)
      → (∀ i → Good (lookup i xs)) → Good (Prod.value xs rs)
    product [] [] good = unit
    product (x ∷ xs) (r ∷ rs) good = multiply (x ^ r) (Prod.value xs rs)
      (power r x (good fz)) (product xs rs (λ i → good (fs i)))

    monomial : (∀ i → Good (lookup i G.variables)) → ∀ rs → Good (G.monomial rs)
    monomial good rs = change (G.variables-product rs) (product G.variables rs good)

    all : (∀ i → Good (lookup i G.variables)) → ∀ p → Good p
    all good = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str) Good good-prop neutral
      (λ rs → ℤ/2-elim (change (sym (DS.base-neutral rs)) neutral) (monomial good rs))
      (λ {p} {q} tp tq → add p q tp tq)
