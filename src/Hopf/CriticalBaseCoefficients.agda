{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalBaseCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; _→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; isSetℕ; snotz; predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Data.Vec using ([]; _∷_)
open import Cubical.Data.FinData.Base using () renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.AdemPresentation using (Op; Sq; _+A_; _*A_; zeroOp; aUnit; aComm)
open import Hopf.ExpansionCoordinates using (singleton-hit; singleton-miss)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull; act-add; act-mul)
open import Hopf.BarLinearity using (act-plus)
open import Hopf.LoopingAction using (tag; tag-cast; untag)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.F2Expressions using (Expr; var; _⊕e_; module Solve)
import Hopf.Dimensions
import Hopf.PrimaryFiber as S
import Hopf.SecondaryExistence as Ext
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBaseAdem as Adem
import Hopf.CriticalBaseCycle as Cycle

private
  X = typ Aux.Column.Column
  Y = S.B 2 18
  module Co = Ext.Coefficients 2 18

  align : ∀ m a b → (m + b) + a ≡ m + (a + b)
  align m a b = sym (+-assoc m b a) ∙ cong (m +_) (+-comm b a)

  fixed : ∀ {W : Type} {n} (p : n ≡ n) (x : S.H n W)
    → subst (λ d → S.H d W) p x ≡ x
  fixed {W} {n} p x = cong (λ e → subst (λ d → S.H d W) e x) (isSetℕ _ _ p refl)
    ∙ substRefl {B = λ d → S.H d W} x

  unit : ∀ {n} (x : Op n) → zeroOp +A x ≡ x
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ x → Q.eq/ _ _ (aUnit x))
  runit : ∀ {n} (x : Op n) → x +A zeroOp ≡ x
  runit = Q.elimProp (λ _ → Q.squash/ _ _) (λ x → Q.eq/ _ _ (aComm x _) ∙ Q.eq/ _ _ (aUnit x))

  h₀ : 0 ≤ 2
  h₀ = ≤-suc (≤-suc ≤-refl)
  h₁ : 1 ≤ 2
  h₁ = ≤-suc ≤-refl
  h₂ : 2 ≤ 2
  h₂ = ≤-refl

  p₀ : S.H 19 Y
  p₀ = ST.∣ (λ y → y 0 h₀) ∣₂
  p₁ : S.H 20 Y
  p₁ = ST.∣ (λ y → y 1 h₁) ∣₂
  p₂ : S.H 22 Y
  p₂ = ST.∣ (λ y → y 2 h₂) ∣₂

  entry₀ : Cycle.vector 0 h₀ 4 refl ≡ Sq 4
  entry₀ = cong₂ _+A_
      (cong₂ _+A_ (singleton-hit 0 4 (Sq 4) h₀ refl)
        (singleton-miss 1 3 (Sq 2 *A Sq 1) 0 h₀ 4 refl snotz) ∙ runit (Sq 4))
      (singleton-miss 2 1 (Sq 1) 0 h₀ 4 refl snotz)
    ∙ runit (Sq 4)
  entry₁ : Cycle.vector 1 h₁ 3 refl ≡ Sq 2 *A Sq 1
  entry₁ = cong₂ _+A_
      (cong₂ _+A_ (singleton-miss 0 4 (Sq 4) 1 h₁ 3 refl (λ p → snotz (sym p)))
        (singleton-hit 1 3 (Sq 2 *A Sq 1) h₁ refl) ∙ unit (Sq 2 *A Sq 1))
      (singleton-miss 2 1 (Sq 1) 1 h₁ 3 refl (λ p → snotz (cong predℕ p)))
    ∙ runit (Sq 2 *A Sq 1)

  term-at : ∀ l (h : l ≤ 2) d (p : d + Hopf.Dimensions.pow2 l ≡ 5)
    → Co.term 5 Cycle.vector l h (≤Dec (Hopf.Dimensions.pow2 l) 5)
      ≡ Co.coord l h d p (Cycle.vector l h d p)
  term-at l h d p = choose (≤Dec (Hopf.Dimensions.pow2 l) 5)
    where
    choose : (test : Dec (Hopf.Dimensions.pow2 l ≤ 5))
      → Co.term 5 Cycle.vector l h test ≡ Co.coord l h d p (Cycle.vector l h d p)
    choose (no bad) = Empty.rec (bad (d , p))
    choose (yes a) = cong (λ b → Co.coord l h (fst b) (snd b) (Cycle.vector l h (fst b) (snd b)))
      (isProp≤ a (d , p))

  term₀ : Co.term 5 Cycle.vector 0 h₀ (≤Dec 1 5) ≡ S.act 19 4 (Sq 4) p₀
  term₀ = term-at 0 h₀ 4 refl ∙ cong (Co.coord 0 h₀ 4 refl) entry₀
    ∙ substRefl {B = λ t → S.H (18 + t) Y} _ ∙ fixed (align 18 4 1) _
  term₁ : Co.term 5 Cycle.vector 1 h₁ (≤Dec 2 5) ≡ S.act 20 3 (Sq 2 *A Sq 1) p₁
  term₁ = term-at 1 h₁ 3 refl ∙ cong (Co.coord 1 h₁ 3 refl) entry₁
    ∙ substRefl {B = λ t → S.H (18 + t) Y} _ ∙ fixed (align 18 3 2) _
  term₂ : Co.term 5 Cycle.vector 2 h₂ (≤Dec 4 5) ≡ S.act 22 1 (Sq 1) p₂
  term₂ = term-at 2 h₂ 1 refl ∙ cong (Co.coord 2 h₂ 1 refl) Cycle.standard-leading
    ∙ substRefl {B = λ t → S.H (18 + t) Y} _ ∙ fixed (align 18 1 4) _

  standard-coefficients : Ext.βClass 2 5 18 Cycle.vector
    ≡ plusH 23 (plusH 23 (S.act 19 4 (Sq 4) p₀) (S.act 20 3 (Sq 2 *A Sq 1) p₁))
      (S.act 22 1 (Sq 1) p₂)
  standard-coefficients = cong₂ (plusH 23) (cong₂ (plusH 23) term₀ term₁) term₂

  c₁ : S.H 13 X
  c₁ = Aux.Column.eval (Aux.Column.coordinate Aux.one)
  c₃ : S.H 15 X
  c₃ = Aux.Column.eval (Aux.Column.coordinate Aux.three)
  c₄ : S.H 16 X
  c₄ = Aux.Column.eval (Aux.Column.coordinate Aux.four)

  scaled : ∀ {a b} (op : Op a) (r : Aux.Column.Row b)
    → tag (12 + (a + b)) (Aux.Column.eval (Aux.Column.scale op r))
      ≡ tag ((12 + b) + a) (S.act (12 + b) a op (Aux.Column.eval r))
  scaled {a} {b} op r = tag-cast (align 12 a b) _

  row₀ : Aux.Column.eval Aux.row₀ ≡ S.act 15 4 (Sq 4) c₃
  row₀ = untag 19 (scaled (Sq 4) (Aux.Column.coordinate Aux.three))
  row₁ : Aux.Column.eval Aux.row₁ ≡ plusH 20 (S.act 13 7 (Sq 7) c₁) (S.act 16 4 (Sq 4) c₄)
  row₁ = cong₂ (plusH 20) (untag 20 (scaled (Sq 7) (Aux.Column.coordinate Aux.one)))
    (untag 20 (scaled (Sq 4) (Aux.Column.coordinate Aux.four)))
  row₂ : Aux.Column.eval Aux.row₂ ≡ plusH 22 (S.act 13 9 (Sq 6 *A Sq 3) c₁)
    (S.act 15 7 (Sq 7 +A (Sq 6 *A Sq 1)) c₃)
  row₂ = cong₂ (plusH 22) (untag 22 (scaled (Sq 6 *A Sq 3) (Aux.Column.coordinate Aux.one)))
    (untag 22 (scaled (Sq 7 +A (Sq 6 *A Sq 1)) (Aux.Column.coordinate Aux.three)))
  psi : Aux.Column.eval Aux.psi-row ≡ plusH 17
    (plusH 17 (S.act 13 4 (Sq 4) c₁) (S.act 15 2 (Sq 2) c₃)) (S.act 16 1 (Sq 1) c₄)
  psi = cong₂ (plusH 17)
    (cong₂ (plusH 17) (untag 17 (scaled (Sq 4) (Aux.Column.coordinate Aux.one)))
      (untag 17 (scaled (Sq 2) (Aux.Column.coordinate Aux.three))))
    (untag 17 (scaled (Sq 1) (Aux.Column.coordinate Aux.four)))

  composite : ∀ n a b (v : Op a) (w : Op b) (x : S.H n X)
    → tag (n + (a + b)) (S.act n (a + b) (v *A w) x)
      ≡ tag ((n + b) + a) (S.act (n + b) a v (S.act n b w x))
  composite n a b v w x = cong (tag (n + (a + b))) (act-mul n a b v w x)
    ∙ tag-cast (align n a b) _

  a b c d e : S.H 23 X
  a = S.act 19 4 (Sq 4) (S.act 15 4 (Sq 4) c₃)
  b = S.act 20 3 (Sq 2 *A Sq 1) (S.act 13 7 (Sq 7) c₁)
  c = S.act 20 3 (Sq 2 *A Sq 1) (S.act 16 4 (Sq 4) c₄)
  d = S.act 22 1 (Sq 1) (S.act 13 9 (Sq 6 *A Sq 3) c₁)
  e = S.act 22 1 (Sq 1) (S.act 15 7 (Sq 7 +A (Sq 6 *A Sq 1)) c₃)

  column₀ : plusH 23 b d ≡ S.act 17 6 (Sq 6) (S.act 13 4 (Sq 4) c₁)
  column₀ = cong₂ (plusH 23) (sym (untag 23 (composite 13 3 7 (Sq 2 *A Sq 1) (Sq 7) c₁)))
      (sym (untag 23 (composite 13 1 9 (Sq 1) (Sq 6 *A Sq 3) c₁)))
    ∙ sym (act-add 13 10 ((Sq 2 *A Sq 1) *A Sq 7) (Sq 1 *A (Sq 6 *A Sq 3)) c₁)
    ∙ cong (λ op → S.act 13 10 op c₁) Adem.matrix-column₀
    ∙ untag 23 (composite 13 6 4 (Sq 6) (Sq 4) c₁)
  column₁ : plusH 23 a e ≡ S.act 17 6 (Sq 6) (S.act 15 2 (Sq 2) c₃)
  column₁ = cong₂ (plusH 23) (sym (untag 23 (composite 15 4 4 (Sq 4) (Sq 4) c₃)))
      (sym (untag 23 (composite 15 1 7 (Sq 1) (Sq 7 +A (Sq 6 *A Sq 1)) c₃)))
    ∙ sym (act-add 15 8 (Sq 4 *A Sq 4) (Sq 1 *A (Sq 7 +A (Sq 6 *A Sq 1))) c₃)
    ∙ cong (λ op → S.act 15 8 op c₃) Adem.matrix-column₁
    ∙ untag 23 (composite 15 6 2 (Sq 6) (Sq 2) c₃)
  column₂ : c ≡ S.act 17 6 (Sq 6) (S.act 16 1 (Sq 1) c₄)
  column₂ = sym (untag 23 (composite 16 3 4 (Sq 2 *A Sq 1) (Sq 4) c₄))
    ∙ cong (λ op → S.act 16 7 op c₄) Adem.matrix-column₂
    ∙ untag 23 (composite 16 6 1 (Sq 6) (Sq 1) c₄)

  cohom-space : Space
  Space.C cohom-space = S.H 23 X
  Space.z cohom-space = zeroH 23
  Space._⊞_ cohom-space = plusH 23
  Space.unit cohom-space = Coh.lUnitₕ 23 {G = ℤ/2}
  Space.comm cohom-space = Coh.commₕ 23 {G = ℤ/2}
  Space.assoc cohom-space = Coh.assocₕ 23 {G = ℤ/2}
  Space.double cohom-space = Coh.+ₕ≡id-ℤ/2 23
  module Normalize = Solve cohom-space

  reorder : plusH 23 (plusH 23 a (plusH 23 b c)) (plusH 23 d e)
    ≡ plusH 23 (plusH 23 (plusH 23 b d) (plusH 23 a e)) c
  reorder = Normalize.solve (a ∷ b ∷ c ∷ d ∷ e ∷ [])
    ((var fz ⊕e (var (fs fz) ⊕e var (fs (fs fz))))
      ⊕e (var (fs (fs (fs fz))) ⊕e var (fs (fs (fs (fs fz))))))
    (((var (fs fz) ⊕e var (fs (fs (fs fz))))
      ⊕e (var fz ⊕e var (fs (fs (fs (fs fz)))))) ⊕e var (fs (fs fz))) refl

  substituted : plusH 23
    (plusH 23 (S.act 19 4 (Sq 4) (Aux.Column.eval Aux.row₀))
      (S.act 20 3 (Sq 2 *A Sq 1) (Aux.Column.eval Aux.row₁)))
    (S.act 22 1 (Sq 1) (Aux.Column.eval Aux.row₂))
    ≡ S.act 17 6 (Sq 6) (Aux.Column.eval Aux.psi-row)
  substituted = cong₂ (plusH 23)
      (cong₂ (plusH 23) (cong (S.act 19 4 (Sq 4)) row₀)
        (cong (S.act 20 3 (Sq 2 *A Sq 1)) row₁
          ∙ act-plus 20 3 (Sq 2 *A Sq 1) _ _))
      (cong (S.act 22 1 (Sq 1)) row₂ ∙ act-plus 22 1 (Sq 1) _ _)
    ∙ reorder ∙ cong₂ (plusH 23) (cong₂ (plusH 23) column₀ column₁) column₂
    ∙ cong (λ x → plusH 23 x (S.act 17 6 (Sq 6) (S.act 16 1 (Sq 1) c₄)))
      (sym (act-plus 17 6 (Sq 6) _ _))
    ∙ sym (act-plus 17 6 (Sq 6) _ _)
    ∙ cong (S.act 17 6 (Sq 6)) (sym psi)

-- This equality is on the actual three-coordinate EM product. The
-- matrix representatives enter only through Diagram.represents.
opaque
  matrix-coefficients : (D : Aux.Diagram.Diagram)
    → S.pull 23 (fst (Aux.Diagram.matrix D)) (Ext.βClass 2 5 18 Cycle.vector)
      ≡ S.act 17 6 (Sq 6) (Aux.Column.eval Aux.psi-row)
  matrix-coefficients D = cong (S.pull 23 (fst β)) standard-coefficients
    ∙ sym (pull-plus 23 (fst β) _ _)
    ∙ cong₂ (plusH 23)
      (sym (pull-plus 23 (fst β) _ _)
        ∙ cong₂ (plusH 23)
          (sym (act-pull 19 4 (Sq 4) (fst β) p₀)
            ∙ cong (S.act 19 4 (Sq 4)) (Aux.Diagram.represents D 0 h₀))
          (sym (act-pull 20 3 (Sq 2 *A Sq 1) (fst β) p₁)
            ∙ cong (S.act 20 3 (Sq 2 *A Sq 1)) (Aux.Diagram.represents D 1 h₁)))
      (sym (act-pull 22 1 (Sq 1) (fst β) p₂)
        ∙ cong (S.act 22 1 (Sq 1)) (Aux.Diagram.represents D 2 h₂))
    ∙ substituted
    where
    β : Aux.Column.Column →∙ Aux.Product.Product
    β = Aux.Diagram.matrix D
