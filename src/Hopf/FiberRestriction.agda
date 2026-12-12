module Hopf.FiberRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.HITs.SetTruncation as ST
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.ActionLaws as Laws
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)

-- Projection forgets coordinates, not paths witnessing the coordinates.
drop-B : ∀ j k m → j ≤ k → S.B k m → S.B j m
drop-B j k m jk b l lj = b l (≤-trans lj jk)

drop-loops : ∀ j k m → j ≤ k → S.ΩB k m → S.ΩB j m
drop-loops j k m jk = cong (drop-B j k m jk)

forget-ell : ∀ j k m (jk : j ≤ k) (γ : S.ΩB k m)
  → S.forget j k m jk (S.ell k m γ) ≡ S.ell j m (drop-loops j k m jk γ)
forget-ell j k m jk γ i = S.f₀ k m .fst , cong-∙ (drop-B j k m jk) (S.primary₀ k m) γ i

restrict-forget : ∀ j k m n (jk : j ≤ k) (x : S.H n (S.F j m))
  → S.restrict k m n (S.pull n (S.forget j k m jk) x)
  ≡ S.pull n (drop-loops j k m jk) (S.restrict j m n x)
restrict-forget j k m n jk = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
  (λ a i → ST.∣ (λ γ → a (forget-ell j k m jk γ i)) ∣₂)

restrict-φ : ∀ i j m (ij : i ≤ j) (gap : ¬ (j ≡ suc i)) (st : A.cycleDegree i j ≤ m)
  → S.restrict j m (m + predℕ (A.cycleDegree i j)) (S.φ i j m ij gap st)
  ≡ S.bar j (A.cycleDegree i j) m (A.z i j ij gap)
restrict-φ i j m ij gap st = S.L j (A.cycleDegree i j) m (A.z i j ij gap)
  (≤-+-≤ (pow2-positive i) (pow2-positive j)) (≤-+-≤ (pow2-mono ij) ≤-refl) st .fst .snd

restrict-forget-φ : ∀ i j k m (ij : i ≤ j) (jk : j ≤ k) (gap : ¬ (j ≡ suc i))
  (st : A.cycleDegree i j ≤ m) → let n = m + predℕ (A.cycleDegree i j) in
    S.restrict k m n (S.pull n (S.forget j k m jk) (S.φ i j m ij gap st))
  ≡ S.pull n (drop-loops j k m jk) (S.bar j (A.cycleDegree i j) m (A.z i j ij gap))
restrict-forget-φ i j k m ij jk gap st =
  restrict-forget j k m n jk (S.φ i j m ij gap st)
  ∙ cong (S.pull n (drop-loops j k m jk)) (restrict-φ i j m ij gap st)
  where n = m + predℕ (A.cycleDegree i j)

-- FiniteSum.foldJ-closed is unary; here we need equality to a *specified*
-- second fold. Keep the same bounded enumeration and skipped diagonal.
module FoldMap {ℓ ℓ' : Level} {X : Type ℓ} {Y : Type ℓ'}
  (f : X → Y) (add : X → X → X) (plus : Y → Y → Y)
  (hom : ∀ x y → f (add x y) ≡ plus (f x) (f y)) where

  bounded : ∀ n (xs : (i : ℕ) → i ≤ n → X) (ys : (i : ℕ) → i ≤ n → Y)
    → (∀ i p → f (xs i p) ≡ ys i p) → f (A.fold≤ n add xs) ≡ A.fold≤ n plus ys
  bounded zero xs ys same = same 0 ≤-refl
  bounded (suc n) xs ys same = hom _ _ ∙ cong₂ plus
    (bounded n (λ i p → xs i (≤-suc p)) (λ i p → ys i (≤-suc p))
               (λ i p → same i (≤-suc p))) (same (suc n) ≤-refl)

  pairs : ∀ k z w (xs : A.J k → X) (ys : A.J k → Y) → f z ≡ w
    → (∀ t → f (xs t) ≡ ys t) → f (A.foldJ k z add xs) ≡ A.foldJ k w plus ys
  pairs k z w xs ys unit same = bounded k _ _ λ j p → bounded j _ _ λ i h → cell i j h p
    where
    cell : ∀ i j h p → f (A.pickJ k z xs i j h p) ≡ A.pickJ k w ys i j h p
    cell i j h p with discreteℕ j (suc i)
    ... | yes _ = unit
    ... | no gap = same (A.pairJ i j h p gap)

import Hopf.BarLinearity as B

-- Evaluation is natural in its whole family of cohomology inputs. At loop
-- projections the pulled coordinates below reduce to the larger projections.
pull-evaluate : ∀ {X Y : Type} j q m (f : X → Y) (xs : B.Coords j m Y) (v : A.L j q)
  → S.pull (m + predℕ q) f (B.Evaluate.ev j q m xs v)
  ≡ B.Evaluate.ev j q m (λ l h → S.pull (predℕ (m + pow2 l)) f (xs l h)) v
pull-evaluate {X} {Y} j q m f xs v = FoldMap.bounded (S.pull n f) (Laws.plusH n) (Laws.plusH n)
  (λ x y → sym (Laws.pull-plus n f x y)) j _ _ (λ l h → cell l h (≤Dec (pow2 l) q))
  where
  n = m + predℕ q
  ys : B.Coords j m X
  ys l h = S.pull (predℕ (m + pow2 l)) f (xs l h)
  cast-act : ∀ s r (p : s + r ≡ n) (a : A.Op r) (x : S.H s Y)
    → S.pull n f (subst (λ b → S.H b Y) p (S.act s r a x))
    ≡ subst (λ b → S.H b X) p (S.act s r a (S.pull s f x))
  cast-act s r p a x = sym (substCommSlice (λ b → S.H b Y) (λ b → S.H b X) (λ b → S.pull b f) p (S.act s r a x))
    ∙ cong (subst (λ b → S.H b X) p) (sym (Laws.act-pull s r a f x))
  cell : ∀ l h (d : Dec (pow2 l ≤ q)) → S.pull n f (B.Evaluate.term j q m xs v l h d)
    ≡ B.Evaluate.term j q m ys v l h d
  cell l h (no _) = refl
  cell l h (yes d) = cast-act (predℕ (m + pow2 l)) (d .fst) (B.index m l q d)
    (v l h (d .fst) (d .snd)) (xs l h)

pull-barL : ∀ j k q m (jk : j ≤ k) (v : A.L j q)
  → S.pull (m + predℕ q) (drop-loops j k m jk) (B.barL j q m v)
  ≡ B.Evaluate.ev j q m (λ l h → B.loopClasses k m l (≤-trans h jk)) v
pull-barL j k q m jk = pull-evaluate j q m (drop-loops j k m jk) (B.loopClasses j m)

module At (k : ℕ) (high : 3 ≤ k) where
  private
    d = pow2 (suc k)
    M = suc d
    X = S.F k M
    Ω = S.ΩB k M
    target = M + d
    n : A.J k → ℕ
    n t = M + predℕ (A.weight t)

  Degrees = (t : A.J k) → n t + A.bDegree k t ≡ target

  private
    input : (t : A.J k) → S.H (n t) X
    input t = S.pull (n t) (S.forget (A.jOf t) k M (A.j≤k t))
      (S.φ (A.iOf t) (A.jOf t) M (A.i≤j t) (A.gap t) (A.bDegree k t , A.balance k t))

  bar-input : (t : A.J k) → S.H (n t) Ω
  bar-input t = S.pull (n t) (drop-loops (A.jOf t) k M (A.j≤k t))
    (S.bar (A.jOf t) (A.weight t) M (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t)))

  private
    term : Degrees → A.J k → S.H target X
    term grade t = subst (λ a → S.H a X) (grade t)
      (S.act (n t) (A.bDegree k t) (A.coefficients k high t) (input t))

  bar-term : Degrees → A.J k → S.H target Ω
  bar-term grade t = subst (λ a → S.H a Ω) (grade t)
    (S.act (n t) (A.bDegree k t) (A.coefficients k high t) (bar-input t))

  restrict-term : ∀ grade t → S.restrict k M target (term grade t) ≡ bar-term grade t
  restrict-term grade t = sym (substCommSlice (λ a → S.H a X) (λ a → S.H a Ω)
      (S.restrict k M) (grade t) (S.act (n t) r op (input t)))
    ∙ cong (subst (λ a → S.H a Ω) (grade t))
        (sym (Laws.act-pull (n t) r op (S.ell k M) (input t))
         ∙ cong (S.act (n t) r op) (restrict-forget-φ (A.iOf t) (A.jOf t) k M
             (A.i≤j t) (A.j≤k t) (A.gap t) (r , A.balance k t)))
    where
    r = A.bDegree k t
    op = A.coefficients k high t

  bar-sum : Degrees → S.H target Ω
  bar-sum grade = A.foldJ k (Laws.zeroH target) (Laws.plusH target) (bar-term grade)

  -- Instantiate grade with Decomposition.At.term-degree; the left hand
  -- side is then judgmentally the restriction of Decomposition.At.rhs.
  restrict-rhs : ∀ grade → S.restrict k M target
    (A.foldJ k (Laws.zeroH target) (Laws.plusH target) (term grade)) ≡ bar-sum grade
  restrict-rhs grade = FoldMap.pairs (S.restrict k M target) (Laws.plusH target) (Laws.plusH target)
    (λ x y → sym (Laws.pull-plus target (S.ell k M) x y)) k _ _
    (term grade) (bar-term grade) refl (restrict-term grade)

  -- The algebraic cancellation uses the unpulled large loop coordinates,
  -- truncated to the row jOf t. The loop projection makes precisely these.
  eval-input : (t : A.J k) → S.H (n t) Ω
  eval-input t = B.Evaluate.ev (A.jOf t) (A.weight t) M
    (λ l h → B.loopClasses k M l (≤-trans h (A.j≤k t)))
    (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t) .fst)

  eval-term : Degrees → A.J k → S.H target Ω
  eval-term grade t = subst (λ a → S.H a Ω) (grade t)
    (S.act (n t) (A.bDegree k t) (A.coefficients k high t) (eval-input t))

  bar-input-evaluate : ∀ t → bar-input t ≡ eval-input t
  bar-input-evaluate t = pull-barL (A.jOf t) k (A.weight t) M (A.j≤k t)
    (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t) .fst)

  restrict-rhs-evaluate : ∀ grade → S.restrict k M target
    (A.foldJ k (Laws.zeroH target) (Laws.plusH target) (term grade))
    ≡ A.foldJ k (Laws.zeroH target) (Laws.plusH target) (eval-term grade)
  restrict-rhs-evaluate grade = restrict-rhs grade
    ∙ cong (A.foldJ k (Laws.zeroH target) (Laws.plusH target))
        (funExt (λ t → cong (λ x → subst (λ a → S.H a Ω) (grade t)
          (S.act (n t) (A.bDegree k t) (A.coefficients k high t) x)) (bar-input-evaluate t)))
