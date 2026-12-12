{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightOldRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; typ; pt)
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.HITs.SetTruncation as ST
open import Hopf.CycleModule using (L)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.LoopingAction using (Gr; tag; tag-cast; down; τ; τ-pull)
import Hopf.PrimaryFiber as S
import Hopf.SecondaryExistence as Secondary
import Hopf.BarLinearity as Bar
import Hopf.LoopClassEvaluation as Loop
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightEvaluation as Evaluation

private
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module At (j : ℕ) (large : 2 ≤ j) where
  module H = Height.At j large
  module M = H.M
  module E = Evaluation.At j large
  open H using (m)
  B : Pointed₀
  B = S.B j m , S.b₀ j m
  projection : M.Column →∙ B
  projection = fst , refl
  loops : typ (Ω M.Column) → S.ΩB j m
  loops = fst (Ω→ projection)

  private
    projected-loop : (γ : typ (Ω M.Column)) → cong fst γ ≡ loops γ
    projected-loop γ i = doubleCompPath-filler refl (cong fst γ) refl i

    drop-include : (γ : typ (Ω M.Column))
      → E.drop (include M.primary γ) ≡ S.ell j m (loops γ)
    drop-include γ = first ∙ cong (S.ell j m) (projected-loop γ)
      where
      first : E.drop (include M.primary γ) ≡ S.ell j m (cong fst γ)
      first i = pt M.Base , cong-∙ fst (snd M.primary) γ i

  opaque
    restriction : ∀ q (v : L j (suc q)) (η : S.H (m + q) (S.F j m))
      → S.restrict j m (m + q) η ≡ Bar.barL j (suc q) m v
      → tag (m + q) (S.pull (m + q) (include M.primary) (S.pull (m + q) E.drop η))
        ≡ down M.Column (tag (m + suc q) (M.eval (M.R.M.old v)))
    restriction q v η res = cong (tag (m + q))
        (pull-comp (m + q) (include M.primary) E.drop η
          ∙ cong (λ f → S.pull (m + q) f η) (funExt drop-include)
          ∙ sym (pull-comp (m + q) loops (S.ell j m) η)
          ∙ cong (S.pull (m + q) loops) (res ∙ sym (Loop.Calculation.trans-total j m q v))
          ∙ sym (τ-pull projection (m + q) top)
          ∙ cong (τ M.Column (m + q))
            (sym (substCommSlice (λ d → S.H d (typ B)) (λ d → S.H d (typ M.Column))
              (λ d → S.pull d fst) (+-suc m q) (Secondary.βClass j (suc q) m v))))
      ∙ cong (down M.Column) (tag-cast (+-suc m q) (M.eval (M.R.M.old v)))
      where
      top : S.H (suc (m + q)) (typ B)
      top = subst (λ d → S.H d (typ B)) (+-suc m q) (Secondary.βClass j (suc q) m v)
