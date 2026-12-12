{-# OPTIONS --safe #-}
module Hopf.SquareTwoTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-zero; +-suc; discreteℕ)
open import Cubical.Data.Vec using ([]; _∷_)
open import Cubical.Data.FinData.Base renaming (zero to fz; suc to fs)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; makeAbGroup)
open import Cubical.Algebra.Monoid.Instances.Nat using (NatMonoid)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DP
import Cubical.Algebra.GradedRing.DirectSumHIT as GR
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.RelationGenerationCore using (annihL; annihR)
open import Hopf.SquareOneDerivative using (tag; cast; assocT; δzero; module Descent)
open import Hopf.SquareOneAdem using (ademD)
open import Hopf.F2Expressions using (var; _⊕e_; module Solve)
open Descent ademD using (derivative; deriv-prod)

-- The actual direct sum of the already presented Steenrod algebra.
-- It lets zero coefficients in different degrees disappear before a
-- calculation is reflected back to its homogeneous component.
opGroup : (n : ℕ) → AbGroup ℓ-zero
opGroup n = makeAbGroup zeroOp _+A_ (λ a → a) Q.squash/
  (Space.assoc (opSpace n)) (Space.runit (opSpace n))
  (Space.double (opSpace n)) (Space.comm (opSpace n))

str : (n : ℕ) → AbGroupStr (Op n)
str n = opGroup n .snd

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]
  distL′ : ∀ {m n} (a : Op m) (b c : Op n) → a *A (b +A c) ≡ a *A b +A a *A c
  distL′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (distL a b c)
  distR′ : ∀ {m n} (a b : Op m) (c : Op n) → (a +A b) *A c ≡ a *A c +A b *A c
  distR′ = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (distR a b c)
  oneL : ∀ {n} (a : Op n) → tag (Sq 0 *A a) ≡ tag a
  oneL a = cong tag (Q.elimProp {P = λ a → Sq 0 *A a ≡ a}
    (λ _ → Q.squash/ _ _) (λ b → Q.eq/ _ _ (unitL b)) a)
  oneR : ∀ {n} (a : Op n) → tag (a *A Sq 0) ≡ tag a
  oneR {n} a = sym (cast (+-zero n) (a *A Sq 0)) ∙ cong tag
    (Q.elimProp {P = λ a → subst Op (+-zero n) (a *A Sq 0) ≡ a} (λ _ → Q.squash/ _ _)
      (λ b → substCommSlice Raw Op (λ _ → rep) (+-zero n) (mul b (sq 0)) ∙ Q.eq/ _ _ (unitR b)) a)

module G = GR.GradedRing-⊕HIT-index NatMonoid Op str
module M = G.GradedRing-⊕HIT-⋆ (Sq 0) _*A_ annihL annihR assocT oneR oneL distL′ distR′

Total : Type
Total = DS.⊕HIT ℕ Op str

z : Total
z = DS.neutral
_⊞_ : Total → Total → Total
_⊞_ = DS._add_
_⋆_ : Total → Total → Total
_⋆_ = M._prod_
infixl 6 _⊞_
infixr 7 _⋆_

embed : ∀ {n} → Op n → Total
embed {n} a = DS.base n a
embed-zero : ∀ n → embed (zeroOp {n}) ≡ z
embed-zero = DS.base-neutral
embed-add : ∀ {n} (a b : Op n) → embed (a +A b) ≡ embed a ⊞ embed b
embed-add {n} a b = sym (DS.base-add n a b)
embed-cast : ∀ {m n} (p : m ≡ n) (a : Op m) → embed (subst Op p a) ≡ embed a
embed-cast p a = cong (λ t → DS.base (t .fst) (t .snd)) (cast p a)

embed-injective : ∀ {n} {a b : Op n} → embed a ≡ embed b → a ≡ b
embed-injective = DP.DecIndec-BaseProperties.base-inj ℕ discreteℕ Op str

reflect : ∀ {m n} (p : m ≡ n) {a : Op m} {b : Op n}
  → embed a ≡ embed b → tag a ≡ tag b
reflect p {a} eq = sym (cast p a) ∙ cong tag (embed-injective (embed-cast p a ∙ eq))

unit : ∀ x → z ⊞ x ≡ x
unit x = DS.addComm z x ∙ DS.addRid x

shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
shuffle a b c d = sym (DS.addAssoc a b (c ⊞ d))
  ∙ cong (a ⊞_) (DS.addAssoc b c d ∙ cong (_⊞ d) (DS.addComm b c) ∙ sym (DS.addAssoc c b d))
  ∙ DS.addAssoc a c (b ⊞ d)

double : ∀ x → x ⊞ x ≡ z
double = DS.DS-Ind-Prop.f ℕ Op str (λ x → x ⊞ x ≡ z) (λ _ → DS.trunc _ _)
  (DS.addRid z)
  (λ n a → DS.base-add n a a ∙ cong embed (Space.double (opSpace n) a) ∙ embed-zero n)
  (λ {x} {y} px py → shuffle x y x y ∙ cong₂ _⊞_ px py ∙ DS.addRid z)

space : Space
space = record
  { C = Total ; z = z ; _⊞_ = _⊞_ ; unit = unit ; comm = DS.addComm
  ; assoc = DS.addAssoc ; double = double }

d-zero : ∀ n → derivative (zeroOp {n}) ≡ zeroOp
d-zero n = refl
d-small : (a : Op 0) → derivative a ≡ zeroOp
d-small = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → δzero a refl)
d-add : ∀ {n} (a b : Op n) → derivative (a +A b) ≡ derivative a +A derivative b
d-add = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ _ _ → refl)

D : Total → Total
D = DS.DS-Rec-Set.f ℕ Op str Total DS.trunc z (λ n a → embed (derivative a)) _⊞_
  DS.addAssoc DS.addRid DS.addComm
  (λ n → embed-zero (predℕ n))
  (λ n a b → DS.base-add (predℕ n) (derivative a) (derivative b) ∙ cong embed (sym (d-add a b)))

private
  homogeneous : ∀ m n (a : Op m) (b : Op n)
    → D (embed a ⋆ embed b) ≡ D (embed a) ⋆ embed b ⊞ embed a ⋆ D (embed b)
  homogeneous zero zero a b = cong embed (deriv-prod 0 0 a b) ∙ embed-zero 0
    ∙ sym (cong₂ _⊞_
      (cong (_⋆ embed b) (cong embed (d-small a) ∙ embed-zero 0))
      (cong (embed a ⋆_) (cong embed (d-small b) ∙ embed-zero 0)) ∙ DS.addRid z)
  homogeneous zero (suc n) a b = cong embed (deriv-prod 0 (suc n) a b)
    ∙ sym (cong (_⊞ (embed a ⋆ D (embed b)))
      (cong (_⋆ embed b) (cong embed (d-small a) ∙ embed-zero 0)) ∙ unit _)
  homogeneous (suc m) zero a b = cong embed (deriv-prod (suc m) 0 a b)
    ∙ sym (cong ((D (embed a) ⋆ embed b) ⊞_)
      (cong (embed a ⋆_) (cong embed (d-small b) ∙ embed-zero 0)) ∙ DS.addRid _)
  homogeneous (suc m) (suc n) a b = cong embed (deriv-prod (suc m) (suc n) a b)
    ∙ embed-add _ _ ∙ cong ((D (embed a) ⋆ embed b) ⊞_)
      (embed-cast (sym (+-suc m n)) (a *A derivative b))

derivation : ∀ a b → D (a ⋆ b) ≡ D a ⋆ b ⊞ a ⋆ D b
derivation = DS.DS-Ind-Prop.f ℕ Op str
  (λ a → ∀ b → D (a ⋆ b) ≡ D a ⋆ b ⊞ a ⋆ D b)
  (λ _ → isPropΠ λ _ → DS.trunc _ _)
  (λ _ → sym (DS.addRid z))
  (λ m a → DS.DS-Ind-Prop.f ℕ Op str
    (λ b → D (embed a ⋆ b) ≡ D (embed a) ⋆ b ⊞ embed a ⋆ D b)
    (λ _ → DS.trunc _ _)
    (sym (DS.addRid z))
    (λ n b → homogeneous m n a b)
    (λ {x} {y} px py → cong₂ _⊞_ px py
      ∙ shuffle (D (embed a) ⋆ x) (embed a ⋆ D x) (D (embed a) ⋆ y) (embed a ⋆ D y)
      ∙ cong₂ _⊞_ (sym (M.prodDistR+ (D (embed a)) x y)) (sym (M.prodDistR+ (embed a) (D x) (D y)))))
  (λ {x} {y} px py b → cong₂ _⊞_ (px b) (py b)
    ∙ shuffle (D x ⋆ b) (x ⋆ D b) (D y ⋆ b) (y ⋆ D b))

second-derivation : ∀ a b → D (D (a ⋆ b)) ≡ D (D a) ⋆ b ⊞ a ⋆ D (D b)
second-derivation a b = cong D (derivation a b)
  ∙ cong₂ _⊞_ (derivation (D a) b) (derivation a (D b))
  ∙ Solve.solve space ((D (D a) ⋆ b) ∷ (D a ⋆ D b) ∷ (a ⋆ D (D b)) ∷ [])
      ((v₀ ⊕e v₁) ⊕e (v₁ ⊕e v₂)) (v₀ ⊕e v₂) refl
  where
  v₀ = var fz
  v₁ = var (fs fz)
  v₂ = var (fs (fs fz))
