{-# OPTIONS --safe #-}
module Hopf.HeightInductionMatrix where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; discreteℕ; +-assoc; +-comm; +-suc; +-zero; injSuc)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2)
open import Hopf.ExpansionCoordinates using (singleton; boundary-singleton; plusCoords; boundary-plus)
open import Hopf.HeightInductionAdem using (module Height)

private
  unit : ∀ {n} (a : Op n) → zeroOp +A a ≡ a
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aUnit a))
  cancel : ∀ {n} (a : Op n) → a +A a ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (char2 a))
  assoc : ∀ {n} (a b c : Op n) → a +A (b +A c) ≡ (a +A b) +A c
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (aAssoc a b c))
  runit : ∀ {n} (a : Op n) → a +A zeroOp ≡ a
  runit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aComm a nul) ∙ Q.eq/ _ _ (aUnit a))
  solve : ∀ {n} (a b : Op n) → a +A b ≡ zeroOp → a ≡ b
  solve a b p = sym (runit a) ∙ cong (a +A_) (sym (cancel b)) ∙ assoc a b b ∙ cong (_+A b) p ∙ unit b

  topCell : ∀ {j k} (v : L j (k + pow2 j)) → boundaryCell v j ≤-refl ≡ v j ≤-refl k refl *A Sq (pow2 j)
  topCell {j} {k} v with ≤Dec (pow2 j) (k + pow2 j)
  ... | no bad = E.rec (bad (k , refl))
  ... | yes b = cong (λ (t : pow2 j ≤ k + pow2 j) → subst Op (t .snd) (v j ≤-refl (t .fst) (t .snd) *A Sq (pow2 j))) (isProp≤ b (k , refl)) ∙ substRefl {B = Op} _

  restrict : ∀ {j n} → L (suc j) n → L j n
  restrict v r le = v r (≤-suc le)

  cell-restrict : ∀ {j n} (v : L (suc j) n) r le → boundaryCell (restrict v) r le ≡ boundaryCell v r (≤-suc le)
  cell-restrict {n = n} v r le with ≤Dec (pow2 r) n
  ... | no _ = refl
  ... | yes _ = refl

  lower-row : ∀ {j k} (v : L (suc j) (k + pow2 (suc j))) → boundary v ≡ zeroOp → v (suc j) ≤-refl k refl ≡ Sq k
    → boundary (restrict v) ≡ Sq k *A Sq (pow2 (suc j))
  lower-row {j} v closed lead = cong (fold≤ j _+A_) (funExt (λ r → funExt (cell-restrict v r)))
    ∙ solve _ _ closed ∙ topCell v ∙ cong (_*A _) lead

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  open Height j large using (h; c; uniform-c)
  h₂ = pow2 (suc j)

  -- Expressions for the target L_j ⊕ A e*, |e*|=3h. Left scalar
  -- multiplication and transport stay in the indicated total degree.
  data Target : ℕ → Type where
    old : ∀ {n} → L j n → Target n
    star : Target (h + h₂)
    sum : ∀ {n} → Target n → Target n → Target n
    scale : ∀ {d n} → Op d → Target n → Target (d + n)
    nil : ∀ {n} → Target n

  ∂ : ∀ {n} → Target n → Op n
  ∂ (old v) = boundary v
  ∂ star = Sq h *A Sq h₂
  ∂ (sum v w) = ∂ v +A ∂ w
  ∂ (scale a v) = a *A ∂ v
  ∂ nil = zeroOp

  private
    p₀ : h₂ + 1 ≡ suc h₂
    p₀ = +-comm h₂ 1
    pj : suc h + h ≡ suc h₂
    pj = refl

  old₀ : L j (suc h₂)
  old₀ = plusCoords (singleton 0 h₂ (Sq h₂)) (singleton j (suc h) c)

  ∂old₀ : boundary old₀ ≡ subst Op p₀ (Sq h₂ *A Sq 1) +A subst Op pj (c *A Sq h)
  ∂old₀ = boundary-plus {j} {suc h₂} (singleton 0 h₂ (Sq h₂)) (singleton j (suc h) c) ∙ cong₂ _+A_
    (boundary-singleton {j} 0 h₂ (Sq h₂) zero-≤ p₀) (boundary-singleton j (suc h) c ≤-refl pj)

  -- A cycle row with the top generator deleted has boundary equal to
  -- that generator's square times Sq^(2h), for ANY normalized family.
  trimmed : ∀ r (le : r ≤ suc j) (gap : ¬ suc j ≡ suc r) → Target (pow2 r + h₂)
  trimmed r le gap = old (restrict (cycles Z r (suc j) le gap .fst))

  ∂trimmed : ∀ r le gap → ∂ (trimmed r le gap) ≡ Sq (pow2 r) *A Sq h₂
  ∂trimmed r le gap = lower-row (cycles Z r (suc j) le gap .fst) (cycles Z r (suc j) le gap .snd) (leading Z r (suc j) le gap)

  row : ∀ r → r ≤ suc j → Target (pow2 r + h₂)
  row zero le = old old₀
  row r@(suc _) le with discreteℕ r j
  ... | yes p = subst (λ t → Target (pow2 t + h₂)) (sym p) star
  ... | no neq = trimmed r le (λ p → neq (sym (injSuc p)))

  Row₀ : Type
  Row₀ = subst Op p₀ (Sq h₂ *A Sq 1) +A subst Op pj (c *A Sq h) ≡ Sq 1 *A Sq h₂

  ∂row : Row₀ → ∀ r le → ∂ (row r le) ≡ Sq (pow2 r) *A Sq h₂
  ∂row R zero le = ∂old₀ ∙ R
  ∂row R r@(suc _) le with discreteℕ r j
  ... | no neq = ∂trimmed r le (λ p → neq (sym (injSuc p)))
  ... | yes p = J (λ t s → ∂ (subst (λ n → Target (pow2 n + h₂)) s star) ≡ Sq (pow2 t) *A Sq h₂)
                  (cong ∂ (substRefl {B = λ n → Target (pow2 n + h₂)} {x = j} star)) (sym p)

  -- Left matrix action on *all coordinates*, not just the generators.
  -- Only a row that has a coefficient in the source degree is read.
  cell : ∀ {n} → L (suc j) n → ∀ r → r ≤ suc j → Target (n + h₂)
  cell {n} v r le with ≤Dec (pow2 r) n
  ... | no _ = nil
  ... | yes (d , p) = subst Target (+-assoc d (pow2 r) h₂ ∙ cong (_+ h₂) p) (scale (v r le d p) (row r le))

  U : ∀ {n} → L (suc j) n → Target (n + h₂)
  U v = fold≤ (suc j) sum (cell v)

  -- The three star coefficients in Z' cancel by the checked c identity.
  star-cancels : (c +A subst Op (+-comm h 1) (Sq h *A Sq 1)) +A (Sq 1 *A Sq h) ≡ zeroOp
  star-cancels = cong (λ x → (x +A b) +A a) uniform-c
    ∙ cong (_+A a) (sym (assoc a b b) ∙ cong (a +A_) (cancel b) ∙ runit a) ∙ cancel a
    where
    a = Sq 1 *A Sq h
    b = subst Op (+-comm h 1) (Sq h *A Sq 1)
