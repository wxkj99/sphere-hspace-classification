{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CartanCoefficientModel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Base using (move4)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH)
open import LW.AdemAlgebra using (raise; raise₂; raise-add; raise-zero; pull-add; pull-cup)
open import LW.AdemRows using (doubleH)
open import LW.AdemHorner using (RP; uH)
open import Hopf.CartanCoefficientGrades using (module Gr)
open import Hopf.CartanCoefficientHorner using (module Horner)
open import Hopf.CartanCoefficientExtract using (module Native)

module Model {ℓ} (W : Type ℓ) (y : H 2 W) (one : H 0 W) where
  Z = RP × W
  C : ℕ → Type ℓ
  C = λ n → H n W
  D : ℕ → Type ℓ
  D = λ n → H n Z
  z : ∀ n → C n
  z = λ n → E.0ₕ n {G = ℤ/2} {A = W}
  w : ∀ n → D n
  w = λ n → E.0ₕ n {G = ℤ/2} {A = Z}
  add : ∀ n → C n → C n → C n
  add = λ n → E._+ₕ_ {n = n} {G = ℤ/2} {A = W}
  plus : ∀ n → D n → D n → D n
  plus = λ n → E._+ₕ_ {n = n} {G = ℤ/2} {A = Z}
  inc : ∀ n → C n → D n
  inc = λ n → pullH {Z = W} {W = Z} n snd
  v = inc 2 y
  U : ∀ n → D n → D (suc n)
  U = λ n → raise n (uH {W = W})
  V : ∀ n → D n → D (2 + n)
  V = λ n → raise₂ n v
  Y : ∀ n → C n → C (2 + n)
  Y = λ n → raise₂ n y

  yz : ∀ n → Y n (z n) ≡ z (2 + n)
  yz zero = Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 0 y
  yz (suc n) = Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 (suc n) y
  iy : ∀ n a → inc _ (Y n a) ≡ V n (inc n a)
  iy zero a = pull-cup 2 0 snd y a
  iy (suc n) a = pull-cup 2 (suc n) snd y a
  va : ∀ n a b → V n (plus n a b) ≡ plus _ (V n a) (V n b)
  va zero = Cup.distrL⌣ {G'' = ℤ/2Ring} 2 0 v
  va (suc n) = Cup.distrL⌣ {G'' = ℤ/2Ring} 2 (suc n) v

  module K = Horner C D z w add plus Y V U inc one yz (λ n → E.lUnitₕ n {G = ℤ/2} {A = W}) (λ n → E.rUnitₕ n {G = ℤ/2} {A = W}) doubleH
    (λ n → E.lUnitₕ n {G = ℤ/2} {A = Z}) (λ n → E.rUnitₕ n {G = ℤ/2} {A = Z})
    (λ n → raise-zero n (uH {W = W})) (λ n → refl) iy (λ n → Gr.r2r1 Z n (uH {W = W}) v) va
  module R = K.R
  module N = Native W

  opaque
    eval-native : ∀ n a → K.eval n a ≡ N.polynomial n a
    eval-native zero a = refl
    eval-native (suc n) a = cong (λ h → plus _ (U n h) (inc _ (a (suc n)))) (eval-native n a)

    linear : ∀ n a b → K.eval n (λ j → add j (a j) (b j)) ≡ plus n (K.eval n a) (K.eval n b)
    linear zero a b = pull-add 0 snd (a 0) (b 0)
    linear (suc n) a b = cong₂ (plus _)
      (cong (U n) (linear n a b) ∙ raise-add n (uH {W = W}) (K.eval n a) (K.eval n b))
      (pull-add _ snd (a (suc n)) (b (suc n)))
      ∙ move4 (U n (K.eval n a)) (U n (K.eval n b)) (inc _ (a (suc n))) (inc _ (b (suc n)))
          (plus (suc n)) (E.assocₕ (suc n)) (E.commₕ (suc n))
  module L = K.Linear linear
