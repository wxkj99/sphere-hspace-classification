{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanProductCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; T; pullH; cupH)
open import LW.AdemHorner using (RP; uH)
open import LW.AdemAlgebra using (raise; pull-cup)
open import Hopf.GeometricAdemExtension using (plus)
open import Hopf.GeometricAdemExpansion using (square; module Total)
open import Hopf.GeometricAdemPolynomial using (module Rows)
import Hopf.CartanCoefficientGrades as Grades
import Hopf.CartanLinearCoefficient as Coefficient

-- Expand a geometric total-square product by two finite Horner
-- integrations. Every resulting coefficient is an ordinary cup product
-- of the actual local square operations.
module At (W : Type) (D : ℕ) where
  module C = Coefficient.At W D
  module G = Grades.Gr (RP × W)
  module A = Grades.Gr W
  module T = Grades.Total W
  open Rows {W} D
  open G using (tag; _•_)

  module Right (y : G.G) where
    apply : ∀ n → H n (RP × W) → H D W
    apply n x = C.graded (tag n x • y)

    opaque
      linear : ∀ n x z → apply n (plus n x z) ≡ plus D (apply n x) (apply n z)
      linear n x z = cong (C.read (n +' y .fst))
          (Cup.distrR⌣ {G'' = ℤ/2Ring} n (y .fst) x z (y .snd))
        ∙ C.linear (n +' y .fst) _ _

      shift : ∀ n x → apply (suc n) (raise n uH x) ≡ apply n x
      shift n x = cong C.graded
        (cong (_• y) (G.r1 n uH x)
          ∙ G.assoc (tag 1 uH) (tag n x) y
          ∙ sym (G.r1 (n +' y .fst) uH (cupH n (y .fst) x (y .snd))))
        ∙ C.shift (n +' y .fst) _

  module Left (x : G.G) where
    apply : ∀ n → H n (RP × W) → H D W
    apply n y = C.graded (x • tag n y)

    opaque
      linear : ∀ n y z → apply n (plus n y z) ≡ plus D (apply n y) (apply n z)
      linear n y z = cong (C.read (x .fst +' n))
          (Cup.distrL⌣ {G'' = ℤ/2Ring} (x .fst) n (x .snd) y z)
        ∙ C.linear (x .fst +' n) _ _

      shift : ∀ n y → apply (suc n) (raise n uH y) ≡ apply n y
      shift n y = cong C.graded
        (cong (x •_) (G.r1 n uH y)
          ∙ G.interchange x (tag 1 uH) (tag n y)
          ∙ sym (G.r1 (x .fst +' n) uH (cupH (x .fst) n (x .snd) y)))
        ∙ C.shift (x .fst +' n) _

  module Product (m n : ℕ) (x : H m W) (y : H n W) where
    module R = Right (T.total (A.tag n y))
    module First = Total.Integrate W m D
      (λ k _ → R.apply k) (λ k _ → R.linear k) (λ k _ → R.shift k)

    term : ℕ → ℕ → H D W
    term i j = C.base ((m + i) +' (n + j))
      (cupH (m + i) (n + j) (square m i x) (square n j y))

    module Column (i : ℕ) where
      a = square m i x
      module L = Left (tag (m + i) (pullH _ snd a))
      module Second = Total.Integrate W n D
        (λ k _ → L.apply k) (λ k _ → L.linear k) (λ k _ → L.shift k)

      opaque
        integrate : R.apply (m + i) (pullH _ snd a) ≡ sum n (term i)
        integrate = Second.integrate y (term i) λ j p eq →
          cong (C.read ((m + i) +' (n + j)))
            (sym (pull-cup (m + i) (n + j) snd a (square n j y)))
          ∙ C.constant ((m + i) +' (n + j)) _

    opaque
      product : C.graded (T.total (A.tag m x) • T.total (A.tag n y))
        ≡ sum m (λ i → sum n (term i))
      product = First.integrate x
          (λ i → R.apply (m + i) (pullH _ snd (square m i x))) (λ _ _ _ → refl)
        ∙ sum-path m (λ i _ → Column.integrate i)

      cartan : C.graded (T.total (A.tag m x A.• A.tag n y))
        ≡ sum m (λ i → sum n (term i))
      cartan = cong C.graded (T.total-prod (A.tag m x) (A.tag n y)) ∙ product
