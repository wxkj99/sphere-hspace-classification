{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightPrefixValue where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.ActionLaws using (plusH; zeroH; zero-cast; act-zero; pull-plus; act-pull)
open import Hopf.LoopingAction using (Gr; tag; tag-cast)
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightEvaluation as Evaluation
import Hopf.CriticalHeightAlgebra as Algebra
import Hopf.CriticalHeightLowTerms as LowTerms
import Hopf.CriticalPrefixEvaluation as Prefix
import Hopf.FiberRestriction as F
import Hopf.HeightCycleFold as Fold
import Hopf.LowValues as Low

private
  pull-self : ∀ j m n (a : S.H n (S.F j m)) → S.pull n (S.forget j j m ≤-refl) a ≡ a
  pull-self j m n = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f i → ST.∣ (λ { (x , p) → f (x , λ r l le → p r l (isProp≤ (≤-trans le ≤-refl) le i)) }) ∣₂)

module At (j : ℕ) (large : 2 ≤ j) (a : A.Coefficients (suc j))
  (low : Low.V j) (next-low : Low.V (suc j)) where
  module H = Height.At j large
  module M = H.M
  module E = Evaluation.At j large
  module C = Algebra.At j large A.normalizedCycles
  module Old = S.Critical j H.t large
  open H using (m; h; h₂; t)

  stable : A.total (suc j) ≤ m
  stable = subst (A.total (suc j) ≤_) (sym m-shape) (1 , refl)
    where
    m-shape : m ≡ 2 + (h₂ + h₂)
    m-shape = cong ((2 + h₂) +_) (double-as-sum h) ∙ sym (+-assoc 2 h₂ h₂)

  module P = Prefix.At j (suc j) m ≤-sucℕ stable a
  N = P.N
  target : A.J j
  target = A.pairJ 0 j zero-≤ ≤-refl C.gap₀
  Gamma : A.Op (h + h₂)
  Gamma = subst A.Op C.gamma-degree (a C.distinguished)

  private
    target-path : (u : A.J j) → A.iOf u ≡ 0 → A.jOf u ≡ j → u ≡ target
    target-path (A.pairJ i l il lj gap) ip lp r = A.pairJ (ip r) (lp r)
      (isProp→PathP (λ s → isProp≤ {m = ip s} {n = lp s}) il zero-≤ r)
      (isProp→PathP (λ s → isProp≤ {m = lp s} {n = j}) lj ≤-refl r)
      (isProp→PathP (λ r → isProp¬ (lp r ≡ suc (ip r))) gap C.gap₀ r)

    target-coefficient : a (P.lift target) ≡ a C.distinguished
    target-coefficient = cong (λ p → a (A.pairJ 0 j zero-≤ p C.gap₀))
      (isProp≤ (≤-trans ≤-refl ≤-sucℕ) ≤-sucℕ)

  opaque
    target-class : P.intermediate target ≡ Old.operation
    target-class = (λ i → S.pull (m + h) (S.forget j j m ≤-refl)
        (S.φ 0 j m zero-≤ (isProp¬ (j ≡ 1) C.gap₀ Old.gap i)
          (isProp≤ (≤-trans (P.b target , A.balance (suc j) (P.lift target)) stable) Old.stable i)))
      ∙ pull-self j m (m + h) Old.operation

  module Along (D : M.Diagram.Diagram) (g : S.SuspP t → typ M.ExtendedFiber)
    (covers : S.pull m g H.S.Lift.u ≡ H.S.input) where
    module L = LowTerms.At.Along j large low next-low D g covers
    Y = S.SuspP t
    f = L.oldMap
    private
      module Single = Fold.WithUnit (zeroH {Y} N) (plusH N)
        (Coh.lUnitₕ N {G = ℤ/2}) (Coh.rUnitₕ N {G = ℤ/2})
      pre : Gr (S.F j m) → Gr Y
      pre (d , x) = tag d (S.pull d f x)
      term : A.J j → S.H N Y
      term u = S.pull N f (P.term u)

    opaque
      term-zero : (u : A.J j) → ¬ ((A.iOf u ≡ 0) × (A.jOf u ≡ j)) → term u ≡ zeroH N
      term-zero u apart = sym (substCommSlice (λ d → S.H d (S.F j m)) (λ d → S.H d Y)
          (λ d → S.pull d f) (P.grade u) (S.act (P.n u) (P.b u) (a (P.lift u)) (P.intermediate u)))
        ∙ cong (subst (λ d → S.H d Y) (P.grade u))
          (sym (act-pull (P.n u) (P.b u) (a (P.lift u)) f (P.intermediate u))
            ∙ cong (S.act (P.n u) (P.b u) (a (P.lift u))) (L.old-vanishes u apart (P.intermediate u))
            ∙ act-zero (P.n u) (P.b u) (a (P.lift u)))
        ∙ zero-cast (P.grade u)

    private
      prefix-form : A.foldJ j (zeroH N) (plusH N) term
        ≡ A.fold≤ j (plusH N) (λ r p → A.fold≤ r (plusH N)
          (λ i u → A.pickJ j (zeroH N) term i r u (≤-trans p ≤-refl)))
      prefix-form = F.FoldMap.bounded (λ z → z) (plusH N) (plusH N) (λ _ _ → refl) j _ _
        (λ r p → F.FoldMap.bounded (λ z → z) (plusH N) (plusH N) (λ _ _ → refl) r _ _
          (λ i u → cong (A.pickJ j (zeroH N) term i r u) (isProp≤ p (≤-trans p ≤-refl))))

    opaque
      singled : S.pull N f P.sum ≡ term target
      singled = F.FoldMap.pairs (S.pull N f) (plusH N) (plusH N)
          (λ x y → sym (pull-plus N f x y)) j (zeroH N) (zeroH N) P.term term refl (λ _ → refl)
        ∙ prefix-form ∙ Single.prefix-hit j j ≤-refl C.gap₀ term (term target)
          (λ u ip lp → cong term (target-path u ip lp)) (λ u bound → term-zero u)

    opaque
      target-value : tag N (term target)
        ≡ E.run Gamma (tag (m + h) (S.pull (m + h) f Old.operation))
      target-value = cong pre (tag-cast (P.grade target)
          (S.act (m + h) (P.b target) (a (P.lift target)) (P.intermediate target)))
        ∙ cong (tag ((m + h) + P.b target))
          (sym (act-pull (m + h) (P.b target) (a (P.lift target)) f (P.intermediate target))
            ∙ cong₂ (S.act (m + h) (P.b target)) target-coefficient
              (cong (S.pull (m + h) f) target-class))
        ∙ (λ i → tag ((m + h) + C.gamma-degree i)
          (S.act (m + h) (C.gamma-degree i)
            (subst-filler A.Op C.gamma-degree (a C.distinguished) i) (S.pull (m + h) f Old.operation)))

    value : tag N (S.pull N f P.sum)
      ≡ E.run Gamma (tag (m + h) (S.pull (m + h) f Old.operation))
    value = cong (tag N) singled ∙ target-value
