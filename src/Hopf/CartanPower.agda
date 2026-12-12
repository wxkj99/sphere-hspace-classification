{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanPower where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; cupH; T; SqH; SqH-top)
open import LW.CohKunneth using (coefficient; T-coefficient)
open import LW.StableVanishing using (vanish)
open import LW.AdemAlgebra using (pull-cup; raise-zero)
open import LW.AdemHorner using (uH)
open import LW.Steenrod.Base using (SqIneq)
open import Hopf.CartanPowerGrades using (module Addition; map-path)
open import Hopf.GradedFamily using (read-family)
open import Hopf.CartanCoefficientModel using (module Model)
open import Hopf.CartanCoefficientGrades using (module Total)

-- The two inputs determine all coefficients of the total square on y.
-- All degrees in the induction below are degrees on RP∞ × W.
module Power (W : Type) (y : H 2 W)
  (unit : SqH 2 0 zero-≤ y ≡ y)
  (odd : SqH 2 1 ≤-sucℕ y ≡ E.0ₕ 3 {G = ℤ/2}) where

  one : H 0 W
  one = Cup.1ₕ {G'' = ℤ/2Ring}
  open Model W y one
  open Total W
  private
    a : D 4
    a = V 2 v
    b : D 4
    b = U 3 (U 2 v)
    poly : N.Array
    poly 2 = y
    poly 4 = cupH 2 2 y y
    poly n = z n

    coeff : ∀ (d : ℕ) (p : d ≤ 4) → coefficient 4 d p {W = W} (T 2 y) ≡ poly d
    coeff 0 p = vanish 2 0 p zero-<suc y
    coeff 1 p = vanish 2 1 p ≤-refl y
    coeff 2 p = cong (λ q → coefficient 4 2 q {W = W} (T 2 y)) (isProp≤ p (SqIneq 2 0 zero-≤))
      ∙ T-coefficient 2 0 zero-≤ {W = W} y ∙ unit
    coeff 3 p = cong (λ q → coefficient 4 3 q {W = W} (T 2 y)) (isProp≤ p (SqIneq 2 1 ≤-sucℕ))
      ∙ T-coefficient 2 1 ≤-sucℕ {W = W} y ∙ odd
    coeff 4 p = cong (λ q → coefficient 4 4 q {W = W} (T 2 y)) (isProp≤ p (SqIneq 2 2 ≤-refl))
      ∙ T-coefficient 2 2 ≤-refl {W = W} y ∙ SqH-top 2 y
    coeff (suc (suc (suc (suc (suc d))))) p =
      Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred (pred-≤-pred p)))))

    opaque
      generator : T 2 y ≡ plus 4 a b
      generator = N.detect 4 poly (T 2 y) coeff ∙ sym (eval-native 4 poly)
        ∙ cong₂ (plus 4) (cong (U 3) (K.drop 2 poly refl ∙ cong (U 2) at-two))
            (pull-cup 2 2 snd y y) ∙ E.commₕ 4 {G = ℤ/2} {A = Z} b a
        where
        at-one : K.eval 1 poly ≡ w 1
        at-one = K.drop 0 poly refl ∙ raise-zero 0 (uH {W = W})
        at-two : K.eval 2 poly ≡ v
        at-two = cong (λ t → plus 2 (U 1 t) v) at-one
          ∙ cong (λ t → plus 2 t v) (raise-zero 1 (uH {W = W})) ∙ E.lUnitₕ 2 v

      constant : T 0 one ≡ inc 0 one
      constant = N.detect 0 R.delta (T 0 one) agree
        where
        agree : ∀ (d : ℕ) (p : d ≤ 0) → coefficient 0 d p {W = W} (T 0 one) ≡ R.delta d
        agree zero p = cong (λ q → coefficient 0 0 q {W = W} (T 0 one)) (isProp≤ p (SqIneq 0 0 ≤-refl))
          ∙ T-coefficient 0 0 ≤-refl {W = W} one ∙ SqH-top 0 one ∙ Cup.1ₕ-⌣ {G'' = ℤ/2Ring} 0 one
        agree (suc d) p = Empty.rec (¬-<-zero p)

    U' : B.G
    U' = B.tag 1 (uH {W = W})
    V' : B.G
    V' = B.tag 2 v

    -- Keep the two raising operations opaque after establishing the
    -- two graded product identities.
    opaque
      VV : ∀ n → D n → D (4 + n)
      VV n x = V (2 + n) (V n x)
      UUV : ∀ n → D n → D (4 + n)
      UUV n x = U (suc (2 + n)) (U (2 + n) (V n x))

      left : ∀ n (x : D n) → B.tag 4 a B.• B.tag n x ≡ B.tag (4 + n) (VV n x)
      left n x = B.assoc V' V' (B.tag n x)
        ∙ cong (V' B.•_) (sym (B.r2 n v x)) ∙ sym (B.r2 (2 + n) v (V n x))

      right : ∀ n (x : D n) → B.tag 4 b B.• B.tag n x ≡ B.tag (4 + n) (UUV n x)
      right n x = B.assoc U' (U' B.• V') (B.tag n x)
        ∙ cong (U' B.•_) (B.assoc U' V' (B.tag n x)
          ∙ cong (U' B.•_) (sym (B.r2 n v x)) ∙ sym (B.r1 (2 + n) (uH {W = W}) (V n x)))
        ∙ sym (B.r1 (suc (2 + n)) (uH {W = W}) (U (2 + n) (V n x)))

    opaque
      multiply-terms : ∀ n (x : D n) → B.tag 4 (plus 4 a b) B.• B.tag n x
        ≡ B.tag (4 + n) (plus (4 + n) (VV n x) (UUV n x))
      multiply-terms n x = Addition.combine Z 4 (4 + n) n a b
        (VV n x) (UUV n x) x (left n x) (right n x)

      multiply-generator : ∀ n (x : D n) → B.tag 4 (T 2 y) B.• B.tag n x
        ≡ B.tag 4 (plus 4 a b) B.• B.tag n x
      multiply-generator n x = Addition.congruent-product Z 4 n (T 2 y) (plus 4 a b) x generator

    opaque
      multiply : ∀ n (x : D n) → B.tag 4 (T 2 y) B.• B.tag n x
        ≡ B.tag (4 + n) (plus (4 + n) (VV n x) (UUV n x))
      multiply n x = multiply-generator n x ∙ multiply-terms n x

  opaque
    power-step : ∀ t → total (A.tag (doubleℕ (suc t)) (R.pow (suc t)))
      ≡ B.tag 4 (T 2 y) B.• total (A.tag (doubleℕ t) (R.pow t))
    power-step t = map-path A.G B.G total
      (A.tag (doubleℕ (suc t)) (R.pow (suc t)))
      (A.tag 2 y A.• A.tag (doubleℕ t) (R.pow t))
      (A.r2 (doubleℕ t) y (R.pow t))
      ∙ total-prod (A.tag 2 y) (A.tag (doubleℕ t) (R.pow t))

  opaque
    unfolding VV UUV
    polynomial-step : ∀ t → B.tag 4 (T 2 y) B.• B.tag (R.limit t) (K.eval (R.limit t) (R.row t))
      ≡ B.tag (R.limit (suc t)) (K.eval (R.limit (suc t)) (R.row (suc t)))
    polynomial-step t = multiply (R.limit t) (K.eval (R.limit t) (R.row t))
      ∙ (λ i → B.tag (R.limit (suc t)) (L.eval-step (R.limit t) (R.row t) (R.row-bound t) (~ i)))

  opaque
    horner : ∀ t → total (A.tag (doubleℕ t) (R.pow t)) ≡ B.tag (R.limit t) (K.eval (R.limit t) (R.row t))
    horner zero i = B.tag 0 (constant i)
    horner (suc t) = power-step t
      ∙ map-path B.G B.G (B.tag 4 (T 2 y) B.•_)
          (total (A.tag (doubleℕ t) (R.pow t)))
          (B.tag (R.limit t) (K.eval (R.limit t) (R.row t))) (horner t)
      ∙ polynomial-step t

  opaque

    total-power : ∀ t → T (doubleℕ t) (R.pow t) ≡ N.polynomial (doubleℕ t +' doubleℕ t) (R.row t)
    total-power t = read-family D (doubleℕ t +' doubleℕ t) (R.limit t)
      (T (doubleℕ t) (R.pow t)) (λ n → K.eval n (R.row t)) (horner t)
      ∙ eval-native (doubleℕ t +' doubleℕ t) (R.row t)
