{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrefixEvaluation where

open import Cubical.Foundations.Prelude hiding (J; lift)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; predℕ; +-assoc; +-comm; +-suc; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull)
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.FiberRestriction as F
import Hopf.BarLinearity as B
import Hopf.CriticalBarExtension as Extension
import Hopf.RelationRows as Rows
import Hopf.RelationGenerationCore as G

private
  align : ∀ M b v d → b + suc v ≡ suc d → (M + v) + b ≡ M + d
  align M b v d path = sym (+-assoc M v b) ∙ cong (M +_)
    (+-comm v b ∙ cong predℕ (sym (+-suc b v) ∙ path))

-- Evaluate a prefix of the G expansion on the smaller actual fiber.
-- Its coefficient degree is total k, while only rows through j occur.
module At (j k m : ℕ) (jk : j ≤ k) (stable : A.total k ≤ m) (a : A.Coefficients k) where
  module R = Rows.At A.normalizedCycles k
  X = S.F j m
  Ω = S.ΩB j m
  q = A.total k
  N = m + predℕ q

  lift : A.J j → A.J k
  lift (A.pairJ i l il lj gap) = A.pairJ i l il (≤-trans lj jk) gap

  n : A.J j → ℕ
  n t = m + predℕ (A.weight t)
  b : A.J j → ℕ
  b t = A.bDegree k (lift t)

  grade : ∀ t → n t + b t ≡ N
  grade t = align m (b t) (predℕ (A.weight t)) (pow2 (suc k))
    (cong (b t +_) (positive-pred _ (≤-trans (pow2-positive (A.iOf t)) ≤SumLeft))
      ∙ A.balance k (lift t))

  private
    bound : ∀ t → A.weight t ≤ m
    bound t = ≤-trans (b t , A.balance k (lift t)) stable

  intermediate : (t : A.J j) → S.H (n t) X
  intermediate t = S.pull (n t) (S.forget (A.jOf t) j m (A.j≤k t))
    (S.φ (A.iOf t) (A.jOf t) m (A.i≤j t) (A.gap t) (bound t))

  term : A.J j → S.H N X
  term t = subst (λ d → S.H d X) (grade t)
    (S.act (n t) (b t) (a (lift t)) (intermediate t))

  sum : S.H N X
  sum = A.foldJ j (zeroH N) (plusH N) term

  private
    coordinate : ∀ l → l ≤ k → Dec (l ≤ j) → S.H (predℕ (m + pow2 l)) Ω
    coordinate l lk (no _) = zeroH (predℕ (m + pow2 l))
    coordinate l lk (yes lj) = B.loopClasses j m l lj

    x : B.Coords k m Ω
    x l lk = coordinate l lk (≤Dec l j)

    x-at : ∀ l lk lj → x l lk ≡ B.loopClasses j m l lj
    x-at l lk lj = choose (≤Dec l j)
      where
      choose : (d : Dec (l ≤ j)) → coordinate l lk d ≡ B.loopClasses j m l lj
      choose (no bad) = Empty.rec (bad lj)
      choose (yes h) = cong (B.loopClasses j m l) (isProp≤ h lj)

    module Ev = B.Evaluate k q m x
    module Lin = B.Linear k q m x

    polynomial : (t : A.J j) → S.H (n t) Ω
    polynomial t = B.Scale.polynomial k m x A.normalizedCycles a (lift t)

  opaque
    restrict-input : ∀ t → S.restrict j m (n t) (intermediate t) ≡ polynomial t
    restrict-input t = F.restrict-forget-φ (A.iOf t) (A.jOf t) j m
        (A.i≤j t) (A.j≤k t) (A.gap t) (bound t)
      ∙ F.pull-barL (A.jOf t) j (A.weight t) m (A.j≤k t)
          (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t) .fst)
      ∙ cong (λ xs → B.Evaluate.ev (A.jOf t) (A.weight t) m xs
          (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t) .fst))
        (funExt λ l → funExt λ h → sym (x-at l (≤-trans h (A.j≤k (lift t))) (≤-trans h (A.j≤k t))))

  opaque
    restrict-term : ∀ t → S.restrict j m N (term t) ≡ Ev.ev (A.scaled A.normalizedCycles a (lift t))
    restrict-term t = sym (substCommSlice (λ d → S.H d X) (λ d → S.H d Ω)
        (S.restrict j m) (grade t) (S.act (n t) (b t) (a (lift t)) (intermediate t)))
      ∙ cong (subst (λ d → S.H d Ω) (grade t))
        (sym (act-pull (n t) (b t) (a (lift t)) (S.ell j m) (intermediate t))
          ∙ cong (S.act (n t) (b t) (a (lift t))) (restrict-input t))
      ∙ sym (B.Scale.At.scales k m x A.normalizedCycles a (lift t) (grade t))

  private
    vector-sum : A.foldJ j (A.zeroL {k} {q}) B.plusL (λ t → A.scaled A.normalizedCycles a (lift t))
      ≡ R.prefixSum a j jk
    vector-sum i l u d p = (F.FoldMap.pairs (λ (v : A.L k q) → v l u d p)
        B.plusL A._+A_ (λ _ _ → refl) j (A.zeroL {k} {q}) A.zeroOp
        (λ t → A.scaled A.normalizedCycles a (lift t))
        (λ t → A.scaled A.normalizedCycles a (lift t) l u d p) refl (λ _ → refl)
      ∙ F.FoldMap.bounded (λ z → z) A._+A_ A._+A_ (λ _ _ → refl) j _ _
        (λ r h → F.FoldMap.bounded (λ z → z) A._+A_ A._+A_ (λ _ _ → refl) r _ _
          (λ e eh → cell l u d p e r eh h))) i
      where
      cell : ∀ l u d p e r eh rh
        → A.pickJ j A.zeroOp (λ t → A.scaled A.normalizedCycles a (lift t) l u d p) e r eh rh
        ≡ A.pickJ k A.zeroOp (λ t → A.scaled A.normalizedCycles a t l u d p) e r eh (≤-trans rh jk)
      cell l u d p e r eh rh with discreteℕ r (suc e)
      ... | yes _ = refl
      ... | no _ = refl

  opaque
    restriction-prefix : S.restrict j m N sum ≡ Ev.ev (R.prefixSum a j jk)
    restriction-prefix = F.FoldMap.pairs (S.restrict j m N)
        (plusH N) (plusH N) (λ x y → sym (pull-plus N (S.ell j m) x y)) j
        (zeroH N) (zeroH N) term (λ t → Ev.ev (A.scaled A.normalizedCycles a (lift t))) refl restrict-term
      ∙ sym (F.FoldMap.pairs Ev.ev B.plusL (plusH N) Lin.ev-plus j
        (A.zeroL {k} {q}) (zeroH N) (λ t → A.scaled A.normalizedCycles a (lift t))
        (λ t → Ev.ev (A.scaled A.normalizedCycles a (lift t))) Lin.ev-zero (λ _ → refl))
      ∙ cong Ev.ev vector-sum

  opaque
    restriction : (v : A.L j q) → R.prefixSum a j jk ≡ G.extend jk v
      → S.restrict j m N sum ≡ B.barL j q m v
    restriction v expansion = restriction-prefix ∙ cong Ev.ev expansion
      ∙ Extension.At.extends j k q m jk x v
      ∙ cong (λ xs → B.Evaluate.ev j q m xs v)
        (funExt λ l → funExt λ h → x-at l (≤-trans h jk) h)
