{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanLinearCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (true)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import LW.CohBase using (H; T; pullH)
open import LW.CohKunneth using (Coeffsˣ)
open import LW.AdemAlgebra using (raise)
open import LW.AdemHorner using (RP; uH)
open import Hopf.GeometricAdemExtension
open import Hopf.GeometricAdemExpansion using (square; module Total)
import Hopf.GeometricAdemDiagonal as Diagonal
import Hopf.CartanCoefficientGrades as Grades

-- A fixed ordinary cohomology coefficient, independent of the residual
-- RP power. This retains the geometric Künneth construction while making
-- multiplication by u invisible to the test.
module At (W : Type) (D : ℕ) where
  open Tests W D
  open Test using (run)
  module B = Base (λ _ → true)
  module E = Extend B.base U (λ _ → refl) (λ _ → refl)
  module G = Grades.Gr (RP × W)

  opaque
    base : ∀ n → H n W → H D W
    base n = B.at n (0 , 0)

    read : ∀ n → H n (RP × W) → H D W
    read n = run E.ext n (0 , 0)

  graded : G.G → H D W
  graded (n , x) = read n x

  opaque
    unfolding base read
    base-indices : ∀ n p q x → B.at n (p , 0) x ≡ B.at n (q , 0) x
    base-indices n p q x with discreteℕ n D
    ... | no _ = refl
    ... | yes _ = refl

    coeff-indices : ∀ n p q (c : Coeffsˣ n W)
      → E.coeff n (p , 0) c ≡ E.coeff n (q , 0) c
    coeff-indices zero p q x = base-indices 0 p q x
    coeff-indices (suc n) p q (c , x) = cong₂ (plus D)
      (coeff-indices n (suc p) (suc q) c) (base-indices (suc n) p q x)

    linear : ∀ n x y → read n (plus n x y) ≡ plus D (read n x) (read n y)
    linear n = Test.linear E.ext n (0 , 0)

    null : ∀ n → read n (zeroH n) ≡ zeroH D
    null n = Test.null E.ext n (0 , 0)

    constant : ∀ n x → read n (pullH n snd x) ≡ base n x
    constant n = E.constant n (0 , 0)

    shift : ∀ n x → read (suc n) (raise n uH x) ≡ read n x
    shift n x = E.shift n (0 , 0) x ∙ coeff-indices n 1 0 (E.expand n x)

    hit : ∀ n (p : n ≡ D) x → base n x ≡ subst (λ d → H d W) p x
    hit n p = B.hit n p 0 0

    miss : ∀ n → ¬ (n ≡ D) → ∀ x → base n x ≡ zeroH D
    miss n p = B.miss n p (0 , 0)

    base-zero : ∀ n → base n (zeroH n) ≡ zeroH D
    base-zero n = Test.null B.base n (0 , 0)

-- Applying the test to a total square extracts the actual local square.
-- The only finite-sum fact used here is the one-column marker lemma.
module Extract (W : Type) (m r : ℕ) where
  module C = At W (m + r)
  module S = Diagonal.Sum {W} (m + r)
  module I = Total.Integrate W m (m + r)
    (λ n _ → C.read n) (λ n _ → C.linear n) (λ n _ → C.shift n)

  opaque
    coefficient : r ≤ m → (x : H m W) → C.read (m +' m) (T m x) ≡ square m r x
    coefficient bound x = I.integrate x (S.marker m (m + r) (square m r x)) column
      ∙ S.pick m (m + r) (square m r x) m
        (λ absent → Empty.rec (absent r bound (+-comm r m)))
      where
      column : ∀ i p → p + i ≡ m
        → C.read (m + i) (pullH _ snd (square m i x))
        ≡ S.marker m (m + r) (square m r x) i
      column i p sum = C.constant (m + i) (square m i x) ∙ value
        where
        value : C.base (m + i) (square m i x)
          ≡ S.marker m (m + r) (square m r x) i
        value with discreteℕ (i + m) (m + r)
        ... | yes e = cong (λ j → C.base (m + j) (square m j x))
            (inj-m+ {m = m} (+-comm m i ∙ e))
          ∙ C.hit (m + r) refl (square m r x) ∙ transportRefl (square m r x)
        ... | no ne = C.miss (m + i) (λ e → ne (+-comm i m ∙ e)) (square m i x)
