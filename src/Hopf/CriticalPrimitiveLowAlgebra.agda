{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveLowAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _∸_; snotz; +-zero; +-comm)
open Cubical.Data.Nat.PlusBis using (+'≡+; +'-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; cupH; SqH; SqH-top)
open import LW.AdemAlgebra using (degree-loop)
open import Hopf.GeometricAdemExtension using (zeroH; plus)
open import Hopf.GeometricAdemExpansion using (square; square-in)
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BoundedKunnethCohomologyBasis using (space)
import Hopf.CartanLinearCoefficient as Coefficient
import Hopf.CartanProductCoefficient as Cartan

opaque
  zeroth : ∀ {W : Type} (x : H 2 W) → square 2 0 x ≡ x
  zeroth {W} x = sym (degree-loop (λ n → H n W) 2 (+-zero 2) (square 2 0 x)) ∙ sq-unit 2 x
  top : ∀ {W : Type} (x : H 2 W) → square 2 2 x ≡ cupH 2 2 x x
  top {W} x = square-in 2 2 ≤-refl x
    ∙ degree-loop (λ n → H n W) 4 (+'≡+ 2 2 ∙ +-comm 2 2) (SqH 2 2 ≤-refl x)
    ∙ SqH-top 2 x
  comm22 : ∀ {W : Type} (x y : H 2 W) → cupH 2 2 x y ≡ cupH 2 2 y x
  comm22 {W} x y = Cup.comm⌣ℤ/2 2 2 x y
    ∙ degree-loop (λ n → H n W) 4 (+'-comm 2 2) (cupH 2 2 y x)

module At (W : Type) where
  private
    module V4 = Space (space 4 W)
    module V6 = Space (space 6 W)
    module C = Coefficient.At W 6

  cube : H 2 W → H 6 W
  cube x = cupH 2 4 x (cupH 2 2 x x)

  opaque
    cancel-summand : (l r d : H 6 W)
      → plus 6 l (plus 6 d r) ≡ plus 6 l r → d ≡ zeroH 6
    cancel-summand l r d h = sym (V6.runit d)
      ∙ cong (plus 6 d) (sym (V6.double r))
      ∙ V6.assoc d r r
      ∙ cong (λ z → plus 6 z r)
        (sym (V6.twice l (plus 6 d r)) ∙ cong (plus 6 l) h ∙ V6.twice l r)
      ∙ V6.double r

  opaque
    square-with-zero : (s y : H 2 W) → cupH 2 2 s s ≡ zeroH 4
      → cupH 2 2 (plus 2 s y) (plus 2 s y) ≡ cupH 2 2 y y
    square-with-zero s y null = Cup.distrR⌣ {G'' = ℤ/2Ring} 2 2 s y (plus 2 s y)
      ∙ cong₂ (plus 4)
        (Cup.distrL⌣ {G'' = ℤ/2Ring} 2 2 s s y
          ∙ cong (λ t → plus 4 t (cupH 2 2 s y)) null ∙ E.lUnitₕ 4 (cupH 2 2 s y))
        (Cup.distrL⌣ {G'' = ℤ/2Ring} 2 2 y s y
          ∙ cong (λ t → plus 4 t (cupH 2 2 y y)) (comm22 y s))
      ∙ V4.twice (cupH 2 2 s y) (cupH 2 2 y y)

    cube-with-zero : (s y : H 2 W) → cupH 2 2 s s ≡ zeroH 4
      → cube (plus 2 s y) ≡ plus 6 (cupH 2 4 s (cupH 2 2 y y)) (cube y)
    cube-with-zero s y null = cong (cupH 2 4 (plus 2 s y)) (square-with-zero s y null)
      ∙ Cup.distrR⌣ {G'' = ℤ/2Ring} 2 4 s y (cupH 2 2 y y)

  module SquareCup (s y : H 2 W) (one-zero : square 2 1 s ≡ zeroH 3)
    (two-zero : square 2 2 s ≡ zeroH 4) where
    private
      module P = Cartan.At.Product W 6 2 2 s y
      target : H 6 W
      target = cupH 2 4 s (cupH 2 2 y y)
      t00 : P.term 0 0 ≡ zeroH 6
      t00 = C.miss 4 (λ p → snotz (cong (λ n → n ∸ 4) (sym p))) _
      t01 : P.term 0 1 ≡ zeroH 6
      t01 = C.miss 5 (λ p → snotz (cong (λ n → n ∸ 5) (sym p))) _
      t02 : P.term 0 2 ≡ target
      t02 = C.hit 6 refl _ ∙ transportRefl _ ∙ cong₂ (cupH 2 4) (zeroth s) (top y)
      t10 : P.term 1 0 ≡ zeroH 6
      t10 = C.miss 5 (λ p → snotz (cong (λ n → n ∸ 5) (sym p))) _
      t11 : P.term 1 1 ≡ zeroH 6
      t11 = cong (C.base 6)
        (cong (λ t → cupH 3 3 t (square 2 1 y)) one-zero
          ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 3 3 (square 2 1 y)) ∙ C.base-zero 6
      t12 : P.term 1 2 ≡ zeroH 6
      t12 = C.miss 7 (λ p → snotz (cong (λ n → n ∸ 6) p)) _
      t20 : P.term 2 0 ≡ zeroH 6
      t20 = cong (C.base 6)
        (cong (λ t → cupH 4 2 t (square 2 0 y)) two-zero
          ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 4 2 (square 2 0 y)) ∙ C.base-zero 6
      t21 : P.term 2 1 ≡ zeroH 6
      t21 = C.miss 7 (λ p → snotz (cong (λ n → n ∸ 6) p)) _
      t22 : P.term 2 2 ≡ zeroH 6
      t22 = C.miss 8 (λ p → snotz (cong (λ n → n ∸ 6) p)) _
      zero-row : plus {W} 6 (plus 6 (zeroH 6) (zeroH 6)) (zeroH 6) ≡ zeroH 6
      zero-row = E.lUnitₕ 6 (zeroH 6) ∙ E.lUnitₕ 6 (zeroH 6)
      row0 : plus 6 (plus 6 (P.term 0 0) (P.term 0 1)) (P.term 0 2) ≡ target
      row0 = cong₂ (plus 6) (cong₂ (plus 6) t00 t01) t02
        ∙ cong (λ t → plus 6 t target) (E.lUnitₕ 6 (zeroH 6)) ∙ E.lUnitₕ 6 target
      row1 : plus 6 (plus 6 (P.term 1 0) (P.term 1 1)) (P.term 1 2) ≡ zeroH 6
      row1 = cong₂ (plus 6) (cong₂ (plus 6) t10 t11) t12 ∙ zero-row
      row2 : plus 6 (plus 6 (P.term 2 0) (P.term 2 1)) (P.term 2 2) ≡ zeroH 6
      row2 = cong₂ (plus 6) (cong₂ (plus 6) t20 t21) t22 ∙ zero-row

    opaque
      formula : square 4 2 (cupH 2 2 s y) ≡ cupH 2 4 s (cupH 2 2 y y)
      formula = sym (Coefficient.Extract.coefficient W 4 2 (2 , refl) (cupH 2 2 s y))
        ∙ P.cartan ∙ cong₂ (plus 6) (cong₂ (plus 6) row0 row1) row2
        ∙ cong (λ t → plus 6 t (zeroH 6)) (E.rUnitₕ 6 target) ∙ E.rUnitₕ 6 target
