{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (Op; Sq)
open import Hopf.Dimensions using (pow2-positive; positive-pred)
open import Hopf.ActionLaws using (zeroH; plusH)
open import Hopf.LoopingAction using (Gr; tag; tag-cast; down; τ)
open import Hopf.CriticalLoopBoundary using (include)
import Hopf.Algebra as A
import Hopf.CycleModule as Cycle
import Hopf.PrimaryFiber as S
import Hopf.CriticalEvaluationCore as Core
import Hopf.FiberRestriction as Fiber
import Hopf.BarLinearity as Bar
import Hopf.CriticalBarExtension as BarExtension
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightAlgebra as Algebra
import Hopf.CriticalHeightCoefficientEvaluation as Coefficients
import Hopf.CriticalHeightCoefficientTotal as Total
import Hopf.CriticalHeightRestrictionLinear as Linear

-- The correction classes are the actual old secondary classes on the
-- next fiber, pulled along the actual chosen matrix map.
module At (j : ℕ) (large : 2 ≤ j) where
  module H = Height.At j large
  open H using (h; h₂; m; n; positive)
  module M = H.M
  module E = Algebra.At j large A.normalizedCycles
  module Co = Coefficients.At j large A.normalizedCycles m
  open E.M using (Target; old; sum; scale)
  q = E.q
  N = n + h₂
  X = typ M.ExtendedFiber

  private
    extension : j ≤ suc j
    extension = ≤-suc ≤-refl
    stable₀ : suc h ≤ n
    stable₀ = ≤-trans (≤-+-≤ (pow2-positive j) ≤-refl) ≤SumRight
    stabled : h₂ ≤ n
    stabled = ≤SumRight

  input₀ : Core.H (n + h) (Core.F (suc j) n)
  input₀ = Core.pull (n + h) (Core.forget j (suc j) n extension)
    (Core.φ 0 j n zero-≤ E.gap₀ stable₀)

  inputd : Core.H (n + predℕ h₂) (Core.F (suc j) n)
  inputd = Core.pull (n + predℕ h₂) (Core.forget j (suc j) n extension)
    (Core.φ j j n ≤-refl E.gapdiag stabled)

  middle-degree : (n + h) + h ≡ N
  middle-degree = sym (+-assoc n h h)

  last-degree : (n + predℕ h₂) + 1 ≡ N
  last-degree = sym (+-assoc n (predℕ h₂) 1)
    ∙ cong (n +_) (+-comm (predℕ h₂) 1 ∙ positive-pred h₂ (pow2-positive (suc j)))

  private
    input₀-restriction : S.restrict (suc j) n (n + h) input₀
      ≡ Bar.barL (suc j) (suc h) n (fst E.padded₀)
    input₀-restriction = Fiber.restrict-forget-φ 0 j (suc j) n zero-≤ extension E.gap₀ stable₀
      ∙ sym (BarExtension.bar-extends j (suc j) (suc h) n extension (fst E.z₀))

    inputd-restriction : S.restrict (suc j) n (n + predℕ h₂) inputd
      ≡ Bar.barL (suc j) h₂ n (fst E.paddedd)
    inputd-restriction = Fiber.restrict-forget-φ j j (suc j) n ≤-refl extension E.gapdiag stabled
      ∙ sym (BarExtension.bar-extends j (suc j) h₂ n extension (fst E.zd))

  module Chosen (D : M.Diagram.Diagram) where
    T : X → Core.F (suc j) n
    T = fst (M.Chosen.T D)

    standard : Core.H N X
    standard = Core.pull N T H.standard
    old₀ : Core.H (n + h) X
    old₀ = Core.pull (n + h) T input₀
    oldd : Core.H (n + predℕ h₂) X
    oldd = Core.pull (n + predℕ h₂) T inputd

    middle : Core.H N X
    middle = subst (λ d → Core.H d X) middle-degree (Core.act (n + h) h (Sq h) old₀)
    last : Core.H N X
    last = subst (λ d → Core.H d X) last-degree (Core.act (n + predℕ h₂) 1 (Sq 1) oldd)
    η : Core.H N X
    η = plusH N (plusH N standard middle) last

    private
      module HX = Total.On X
      module HC = Total.On (typ M.Column)
      module Tr = Linear.Transgression M.Column
      module HL = Tr.L
      module Pull = Linear.Pull (include M.primary)
      eTag : ∀ {r} → Target r → Gr (typ M.Column)
      eTag {r} v = tag (m + r) (M.eval v)

      eCast : ∀ {r s} (p : r ≡ s) (v : Target r)
        → HC.embed (M.eval (subst Target p v)) ≡ HC.embed (M.eval v)
      eCast p v i = HC.embed (M.eval (subst-filler Target p v (~ i)))

      eScale : ∀ {d r} (a : Op d) (v : Target r)
        → HC.embed (M.eval (scale a v)) ≡ HC.apply a (HC.embed (M.eval v))
      eScale {d} {r} a v = HC.embed-cast
        (sym (+-assoc m r d) ∙ cong (m +_) (+-comm r d)) (Core.act (m + r) d a (M.eval v))

      substitute : ∀ r → 0 < r → (v : Cycle.L (suc j) r)
        → (x : Core.H (n + predℕ r) (Core.F (suc j) n))
        → S.restrict (suc j) n (n + predℕ r) x ≡ Bar.barL (suc j) r n v
        → tag (n + predℕ r) (Core.pull (n + predℕ r) (include M.primary)
            (Core.pull (n + predℕ r) T x))
          ≡ down M.Column (eTag (E.M.U v))
      substitute zero positive v x res = Empty.rec (¬-<-zero positive)
      substitute (suc r) positive v x res = M.Substitution.restriction D r v x res

      standard-total : Pull.map (HX.embed standard)
        ≡ Tr.lower (HC.embed (M.eval (E.M.U E.S.vector)))
      standard-total = cong Tr.graded (M.Standard.restriction D positive)
        ∙ sym (Tr.lower-base (m + q) (M.eval (E.M.U E.S.vector)))

      old₀-total : Pull.map (HX.embed old₀)
        ≡ Tr.lower (HC.embed (M.eval (E.M.U (fst E.padded₀))))
      old₀-total = cong Tr.graded (substitute (suc h) zero-<suc (fst E.padded₀) input₀ input₀-restriction)
        ∙ sym (Tr.lower-base (m + (suc h + h₂)) (M.eval (E.M.U (fst E.padded₀))))

      oldd-total : Pull.map (HX.embed oldd)
        ≡ Tr.lower (HC.embed (M.eval (E.M.U (fst E.paddedd))))
      oldd-total = cong Tr.graded (substitute h₂ (pow2-positive (suc j)) (fst E.paddedd) inputd inputd-restriction)
        ∙ sym (Tr.lower-base (m + (h₂ + h₂)) (M.eval (E.M.U (fst E.paddedd))))

      scaled-total : ∀ {r d b} (a : Op d) (x : Core.H r X) (v : Target b)
        (grade : r + d ≡ N)
        → Pull.map (HX.embed x) ≡ Tr.lower (HC.embed (M.eval v))
        → Pull.map (HX.embed (subst (λ n → Core.H n X) grade (Core.act r d a x)))
          ≡ Tr.lower (HC.embed (M.eval (scale a v)))
      scaled-total {r} {d} {b} a x v grade same =
        cong Pull.map (HX.embed-cast grade (Core.act r d a x))
        ∙ Pull.map-action r d a x ∙ cong (HL.apply a) same
        ∙ sym (Tr.lower-action (m + b) (≤-trans positive ≤SumLeft) d a (M.eval v))
        ∙ cong Tr.lower (sym (eScale a v))

      middleTarget : Target q
      middleTarget = subst Target E.middle-degree (scale (Sq h) (E.M.U (fst E.padded₀)))
      lastTarget : Target q
      lastTarget = scale (Sq 1) (E.M.U (fst E.paddedd))

      middle-total : Pull.map (HX.embed middle) ≡ Tr.lower (HC.embed (M.eval middleTarget))
      middle-total = scaled-total (Sq h) old₀ (E.M.U (fst E.padded₀)) middle-degree old₀-total
        ∙ cong Tr.lower (sym (eCast E.middle-degree (scale (Sq h) (E.M.U (fst E.padded₀)))))
      last-total : Pull.map (HX.embed last) ≡ Tr.lower (HC.embed (M.eval lastTarget))
      last-total = scaled-total (Sq 1) oldd (E.M.U (fst E.paddedd)) last-degree oldd-total

      target-sum : HC.embed (M.eval E.Zexpr)
        ≡ (HC.embed (M.eval (E.M.U E.S.vector)) HC.⊞ HC.embed (M.eval middleTarget)) HC.⊞ HC.embed (M.eval lastTarget)
      target-sum = HC.embed-add (m + q) _ _
        ∙ cong₂ HC._⊞_ (HC.embed-add (m + q) _ _) refl

      total-restriction : HL.embed (Core.pull N (include M.primary) η)
        ≡ Tr.lower (HC.embed (M.eval E.Zexpr))
      total-restriction = cong Pull.map (HX.embed-add N _ _
          ∙ cong₂ HX._⊞_ (HX.embed-add N standard middle) refl)
        ∙ cong₂ HL._⊞_ (cong₂ HL._⊞_ standard-total middle-total) last-total
        ∙ sym (cong Tr.lower target-sum)

      degree : m + q ≡ suc N
      degree = +-suc m (h₂ + h₂) ∙ cong suc (+-assoc m h₂ h₂)
      top : Core.H (suc N) (typ M.Column)
      top = subst (λ d → Core.H d (typ M.Column)) degree (M.eval E.Zexpr)

    opaque
      restriction : tag N (Core.pull N (include M.primary) η)
        ≡ down M.Column (tag (m + q) (M.eval E.Zexpr))
      restriction = cong (tag N) (HL.injective
          (total-restriction ∙ sym (cong Tr.lower (HC.embed-cast degree (M.eval E.Zexpr)))))
        ∙ cong (down M.Column) (tag-cast degree (M.eval E.Zexpr))

    opaque
      old-restriction : tag N (Core.pull N (include M.primary) η)
        ≡ down M.Column (tag (m + q) (M.eval (old (fst E.Zprime))))
      old-restriction = restriction ∙ cong (down M.Column) (cong (tag (m + q)) Co.expression)
