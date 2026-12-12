{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightAmbiguity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.AdemPresentation using (Op)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull)
open import Hopf.LoopingAction using (Gr; tag; tag-cast)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.PrimaryFiber as S
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightExactness as Exact
import Hopf.CriticalHeightRemainder as Remainder

private
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  IsZero : ∀ {X : Type} → Gr X → Type
  IsZero (d , x) = x ≡ zeroH d

  equal-of-sum-zero : ∀ {X : Type} n (x y : S.H n X)
    → plusH n x y ≡ zeroH n → x ≡ y
  equal-of-sum-zero n x y killed = sym (Coh.rUnitₕ n {G = ℤ/2} x)
    ∙ cong (plusH n x) (sym (Coh.+ₕ≡id-ℤ/2 n y))
    ∙ Coh.assocₕ n {G = ℤ/2} x y y
    ∙ cong (λ z → plusH n z y) killed ∙ Coh.lUnitₕ n {G = ℤ/2} y

module At (j : ℕ) (large : 2 ≤ j) where
  module H = Height.At j large
  module M = H.M
  open H using (m; n; h₂; t; positive)
  q = h₂ + h₂
  N = n + h₂
  X = typ M.ExtendedFiber
  Y = Core.SuspP t
  grade : m + q ≡ N
  grade = +-assoc m h₂ h₂

  private
    m-shape : m ≡ 2 + (h₂ + h₂)
    m-shape = cong ((2 + h₂) +_) (double-as-sum H.h) ∙ sym (+-assoc 2 h₂ h₂)
    q-small : q < m
    q-small = subst (q <_) (sym m-shape) (1 , refl)

  module Along (g : Y → X) (covers : S.pull m g H.S.Lift.u ≡ H.S.input) where
    private
      pre : Gr (S.K m) → Gr Y
      pre (d , x) = tag d (S.pull d (λ y → fst (g y)) x)

      from-primary : (η : S.H N X)
        → (θ : S.H N (S.K m)) → S.pull N fst θ ≡ η
        → (a : Op q) → S.rho m q a ≡ subst (λ d → S.H d (S.K m)) (sym grade) θ
        → tag N (S.pull N g η) ≡ tag (m + q) (S.act m q a H.S.input)
      from-primary η θ image a represents = cong (tag N)
          (cong (S.pull N g) (sym image) ∙ pull-comp N g fst θ)
        ∙ cong pre (sym (tag-cast (sym grade) θ)
          ∙ cong (tag (m + q)) (sym represents))
        ∙ cong (tag (m + q))
          (sym (act-pull m q a (λ y → fst (g y)) (S.ι m))
            ∙ cong (S.act m q a) covers)

    -- Exactness and stable recognition produce the primary remainder;
    -- the actual suspended polynomial calculation kills every such term.
    opaque
      kernel-vanishes : (η : S.H N X)
        → S.pull N (include M.primary) η ≡ zeroH N
        → S.pull N g η ≡ zeroH N
      kernel-vanishes η killed = PT.rec (ST.squash₂ _ _) from-base (Exact.At.exact j large η killed)
        where
        from-base : Σ[ θ ∈ S.H N (S.K m) ] (S.pull N fst θ ≡ η)
          → S.pull N g η ≡ zeroH N
        from-base (θ , image) = PT.rec (ST.squash₂ _ _) finish
          (S.A′ m q positive q-small (subst (λ d → S.H d (S.K m)) (sym grade) θ))
          where
          finish : Σ[ a ∈ Op q ] (S.rho m q a ≡ subst (λ d → S.H d (S.K m)) (sym grade) θ)
            → S.pull N g η ≡ zeroH N
          finish (a , represents) = subst IsZero (sym (from-primary η θ image a represents))
            (Remainder.At.vanishes j large a)

    opaque
      same-value : (x y : S.H N X)
        → S.pull N (include M.primary) x ≡ S.pull N (include M.primary) y
        → S.pull N g x ≡ S.pull N g y
      same-value x y same = equal-of-sum-zero N (S.pull N g x) (S.pull N g y)
        (pull-plus N g x y ∙ kernel-vanishes (plusH N x y) in-kernel)
        where
        in-kernel : S.pull N (include M.primary) (plusH N x y) ≡ zeroH N
        in-kernel = sym (pull-plus N (include M.primary) x y)
          ∙ cong (plusH N (S.pull N (include M.primary) x)) (sym same)
          ∙ Coh.+ₕ≡id-ℤ/2 N (S.pull N (include M.primary) x)
