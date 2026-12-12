{-# OPTIONS --safe #-}
module Hopf.RelationGenerationCore where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ; +-assoc)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates using (zeroCoords; plusCoords; boundary-zero; boundary-plus)
open import Hopf.BarSplitting
open import Hopf.BarSplittingLinear using (Space)
import Cubical.HITs.SetQuotients as Q

extend : ∀ {i j q} → i ≤ j → L i q → L j q
extend {i} le v l h d p with ≤Dec l i
... | yes small = v l small d p
... | no _ = zeroOp

restrict : ∀ {j q} → L (suc j) q → L j q
restrict v l h = v l (≤-suc h)

TopZero : ∀ {j q} → L j q → Type
TopZero {j} v = ∀ d p → v j ≤-refl d p ≡ zeroOp

restore : ∀ {j q} (v : L (suc j) q) → TopZero v → extend (≤-suc ≤-refl) (restrict v) ≡ v
restore {j} v gone = funExt λ l → funExt λ h → funExt λ d → funExt λ p → at l h d p
  where
  at : ∀ l (h : l ≤ suc j) d p → extend (≤-suc ≤-refl) (restrict v) l h d p ≡ v l h d p
  at l h d p with ≤Dec l j
  ... | yes small = cong (λ u → v l u d p) (isProp≤ _ _)
  ... | no n = sym (subst (λ l → ∀ h d p → v l h d p ≡ zeroOp) (sym eq) (λ h d p → cong (λ u → v _ u d p) (isProp≤ h ≤-refl) ∙ gone d p) h d p)
    where eq = ≤-antisym h (<-asym' (λ w → n (pred-≤-pred w)))

fold-cong : ∀ {n} j (f g : (u : ℕ) → u ≤ j → Op n) → (∀ u h → f u h ≡ g u h) → fold≤ j _+A_ f ≡ fold≤ j _+A_ g
fold-cong zero f g eq = eq 0 ≤-refl
fold-cong (suc j) f g eq = cong₂ _+A_ (fold-cong j _ _ (λ l h → eq l (≤-suc h))) (eq _ ≤-refl)

split-boundary : ∀ {j q} (v : L (suc j) q) → boundary v ≡ boundary (restrict v) +A boundaryCell v (suc j) ≤-refl
split-boundary {j} {q} v = cong (_+A boundaryCell v (suc j) ≤-refl) (fold-cong j _ _ eq)
  where
  eq : ∀ l h → boundaryCell v l (≤-suc h) ≡ boundaryCell (restrict v) l h
  eq l h with ≤Dec (pow2 l) q
  ... | yes _ = refl
  ... | no _ = refl

cell-at : ∀ {j q} (v : L j q) l h d (p : d + pow2 l ≡ q) → boundaryCell v l h ≡ subst Op p (v l h d p *A Sq (pow2 l))
cell-at {q = q} v l h d p with ≤Dec (pow2 l) q
... | no n = E.rec (n (d , p))
... | yes b = cong (λ u → subst Op (u .snd) (v l h (u .fst) (u .snd) *A Sq (pow2 l))) (isProp≤ b (d , p))

annihL : ∀ {d r} (z : Op r) → zeroOp {d} *A z ≡ zeroOp
annihL {d} z = cong (_*A z) (sym (Space.double (opSpace d) zeroOp)) ∙ dist zeroOp zeroOp z ∙ Space.double (opSpace _) (zeroOp {d} *A z)
  where
  dist : ∀ {a b} (x y : Op a) (z : Op b) → (x +A y) *A z ≡ (x *A z) +A (y *A z)
  dist = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (distR a b c)

annihR : ∀ {d r} (a : Op d) → a *A zeroOp {r} ≡ zeroOp
annihR {r = r} a = cong (a *A_) (sym (Space.double (opSpace r) zeroOp)) ∙ dist a zeroOp zeroOp ∙ Space.double (opSpace _) (a *A zeroOp {r})
  where
  dist : ∀ {a b} (x : Op a) (y z : Op b) → x *A (y +A z) ≡ (x *A y) +A (x *A z)
  dist = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (distL a b c)

cell-gone : ∀ {j q} (v : L j q) → TopZero v → boundaryCell v j ≤-refl ≡ zeroOp
cell-gone {j} {q} v gone with ≤Dec (pow2 j) q
... | no _ = refl
... | yes (d , p) = cong (subst Op p) (cong (_*A Sq (pow2 j)) (gone d p) ∙ annihL {d} (Sq (pow2 j))) ∙ fromPathP (λ i → zeroOp {p i})

restrict-cycle : ∀ {j q} (v : L (suc j) q) → boundary v ≡ zeroOp → TopZero v → boundary (restrict v) ≡ zeroOp
restrict-cycle {q = q} v cyc gone = sym (Space.runit (opSpace q) _) ∙ cong (boundary (restrict v) +A_) (sym (cell-gone v gone)) ∙ sym (split-boundary v) ∙ cyc

-- Explicit homogeneous coefficients: atom at the current row; inclusions from
-- earlier rows carry their original coefficients unchanged. No general solver.
data Combination : ℕ → ℕ → Type where
  emptyC : ∀ {j q} → Combination j q
  plusC : ∀ {j q} → Combination j q → Combination j q → Combination j q
  atomC : ∀ {j k} i → i ≤ j → ¬ (j ≡ suc i) → Op k → Combination j (k + cycleDegree i j)
  lowerC : ∀ {j q} → Combination j q → Combination (suc j) q

interpret : NormalizedFamily → ∀ {j q} → Combination j q → L j q
interpret F emptyC = zeroCoords
interpret F (plusC x y) = plusCoords (interpret F x) (interpret F y)
interpret F (atomC {j} i h gap a) = Act.scale a (cycles F i j h gap .fst)
interpret F (lowerC t) = extend (≤-suc ≤-refl) (interpret F t)
