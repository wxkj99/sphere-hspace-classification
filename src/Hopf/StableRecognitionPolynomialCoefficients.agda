{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionPolynomialCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; snotz)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; T; pullH)
open import LW.CohKunneth using (Coeffsˣ; Kunnethˣ; coefficient)
open import LW.CohFinite using (boundedˣ-β)
open import LW.Steenrod.SumTemp2 using (projˣ; lastˣ)
open import LW.AdemAlgebra using (raise; raise-zero)
open import LW.AdemHorner using
  (RP; uH; eval; eval-inverse; zeros; plusCoeffs; eval-add; eval-zero;
   constantCoeffs; eval-constant)
open import Hopf.GeometricAdemExtension using (zeroH; plus)
import Hopf.GeometricAdemExpansion as Square
import Hopf.StableRecognitionCohomologyTotal as Total

-- A coefficient of the actual polynomial Künneth decomposition, now
-- retaining its degree in the cohomology direct sum. This is defined on
-- all classes and has no assumption about polynomial support.
module At (X : Type) where
  module A = Total.On X
  module B = Total.On (RP × X)
  module P = Total.Pull {X = RP × X} snd
  u = B.embed (uH {W = X})

  array : (e n : ℕ) → Coeffsˣ n X → A.Total
  array zero n c = A.embed (lastˣ (λ n → H n X) n c)
  array (suc e) zero c = A.z
  array (suc e) (suc n) (c , a) = array e n c

  private
    expand : ∀ n → H n (RP × X) → Coeffsˣ n X
    expand n = Iso.fun (Kunnethˣ n X)

    section : ∀ n c → expand n (eval n c) ≡ c
    section n c = cong (expand n) (eval-inverse n c) ∙ Iso.sec (Kunnethˣ n X) c
    retract : ∀ n a → eval n (expand n a) ≡ a
    retract n a = eval-inverse n (expand n a) ∙ Iso.ret (Kunnethˣ n X) a

    expand-add : ∀ n x y → expand n (plus n x y)
      ≡ plusCoeffs n (expand n x) (expand n y)
    expand-add n x y = cong (expand n)
      (sym (cong₂ (plus n) (retract n x) (retract n y))
        ∙ sym (eval-add n (expand n x) (expand n y)))
      ∙ section n (plusCoeffs n (expand n x) (expand n y))

    expand-zero : ∀ n → expand n (zeroH n) ≡ zeros n
    expand-zero n = cong (expand n) (sym (eval-zero n)) ∙ section n (zeros n)

    expand-constant : ∀ n x → expand n (pullH n snd x) ≡ constantCoeffs n x
    expand-constant n x = cong (expand n) (sym (eval-constant n x))
      ∙ section n (constantCoeffs n x)

    expand-shift : ∀ n x → expand (suc n) (raise n uH x) ≡ (expand n x , zeroH (suc n))
    expand-shift n x = cong (expand (suc n))
      (cong (raise n uH) (sym (retract n x))
        ∙ sym (E.rUnitₕ (suc n) (raise n uH (eval n (expand n x)))))
      ∙ section (suc n) (expand n x , zeroH (suc n))

    array-zero : ∀ e n → array e n (zeros n) ≡ A.z
    array-zero zero zero = A.embed-zero 0
    array-zero zero (suc n) = A.embed-zero (suc n)
    array-zero (suc e) zero = refl
    array-zero (suc e) (suc n) = array-zero e n

    array-add : ∀ e n c d → array e n (plusCoeffs n c d)
      ≡ array e n c A.⊞ array e n d
    array-add zero zero c d = A.embed-add 0 c d
    array-add zero (suc n) c d = A.embed-add (suc n) (c .snd) (d .snd)
    array-add (suc e) zero c d = sym (A.add-unit A.z)
    array-add (suc e) (suc n) c d = array-add e n (c .fst) (d .fst)

  ordinary : ∀ e n → H n (RP × X) → A.Total
  ordinary e n x = array e n (expand n x)

  ordinary-zero : ∀ e n → ordinary e n (zeroH n) ≡ A.z
  ordinary-zero e n = cong (array e n) (expand-zero n) ∙ array-zero e n
  ordinary-add : ∀ e n x y → ordinary e n (plus n x y)
    ≡ ordinary e n x A.⊞ ordinary e n y
  ordinary-add e n x y = cong (array e n) (expand-add n x y)
    ∙ array-add e n (expand n x) (expand n y)

  read : ℕ → B.Total → A.Total
  read e = DS.DS-Rec-Set.f ℕ (λ n → H n (RP × X)) B.str A.Total A.setTotal A.z
    (ordinary e) A._⊞_ A.add-assoc A.add-unit A.add-comm
    (ordinary-zero e) (λ n x y → sym (ordinary-add e n x y))

  private
    array-constant-zero : ∀ n x → array 0 n (constantCoeffs n x) ≡ A.embed x
    array-constant-zero zero x = refl
    array-constant-zero (suc n) x = refl
    array-constant-positive : ∀ e n x → array (suc e) n (constantCoeffs n x) ≡ A.z
    array-constant-positive e zero x = refl
    array-constant-positive e (suc n) x = array-zero e n

  opaque
    constant-zero : ∀ x → read 0 (P.map x) ≡ x
    constant-zero = DS.DS-Ind-Prop.f ℕ (λ n → H n X) A.str
      (λ x → read 0 (P.map x) ≡ x) (λ _ → A.setTotal _ _) refl
      (λ n x → cong (array 0 n) (expand-constant n x) ∙ array-constant-zero n x)
      (λ p q → cong₂ A._⊞_ p q)

    constant-positive : ∀ e x → read (suc e) (P.map x) ≡ A.z
    constant-positive e = DS.DS-Ind-Prop.f ℕ (λ n → H n X) A.str
      (λ x → read (suc e) (P.map x) ≡ A.z) (λ _ → A.setTotal _ _) refl
      (λ n x → cong (array (suc e) n) (expand-constant n x) ∙ array-constant-positive e n x)
      (λ p q → cong₂ A._⊞_ p q ∙ A.add-unit A.z)

    shift-zero : ∀ x → read 0 (u B.⊗ x) ≡ A.z
    shift-zero = DS.DS-Ind-Prop.f ℕ (λ n → H n (RP × X)) B.str
      (λ x → read 0 (u B.⊗ x) ≡ A.z) (λ _ → A.setTotal _ _) refl
      (λ n x → cong (read 0) (sym (cong B.forget (B.G.r1 n uH x)))
        ∙ cong (array 0 (suc n)) (expand-shift n x) ∙ A.embed-zero (suc n))
      (λ p q → cong₂ A._⊞_ p q ∙ A.add-unit A.z)

    shift-positive : ∀ e x → read (suc e) (u B.⊗ x) ≡ read e x
    shift-positive e = DS.DS-Ind-Prop.f ℕ (λ n → H n (RP × X)) B.str
      (λ x → read (suc e) (u B.⊗ x) ≡ read e x) (λ _ → A.setTotal _ _) refl
      (λ n x → cong (read (suc e)) (sym (cong B.forget (B.G.r1 n uH x)))
        ∙ cong (array (suc e) (suc n)) (expand-shift n x))
      (λ p q → cong₂ A._⊞_ p q)

  monomial : ℕ → A.Total → B.Total
  monomial e x = B.power e u B.⊗ P.map x

  opaque
    monomial-hit : ∀ e x → read e (monomial e x) ≡ x
    monomial-hit zero x = cong (read 0) (B.unit-mul (P.map x)) ∙ constant-zero x
    monomial-hit (suc e) x = cong (read (suc e))
      (sym (B.mul-assoc u (B.power e u) (P.map x)))
      ∙ shift-positive e (monomial e x) ∙ monomial-hit e x

    monomial-miss : ∀ e f → (e ≡ f → Empty.⊥) → ∀ x → read e (monomial f x) ≡ A.z
    monomial-miss zero zero apart x = Empty.rec (apart refl)
    monomial-miss zero (suc f) apart x = cong (read 0)
      (sym (B.mul-assoc u (B.power f u) (P.map x))) ∙ shift-zero (monomial f x)
    monomial-miss (suc e) zero apart x = cong (read (suc e)) (B.unit-mul (P.map x)) ∙ constant-positive e x
    monomial-miss (suc e) (suc f) apart x = cong (read (suc e))
      (sym (B.mul-assoc u (B.power f u) (P.map x)))
      ∙ shift-positive e (monomial f x) ∙ monomial-miss e f (λ p → apart (cong suc p)) x

  private
    array-projection : ∀ n d (p : d ≤ n) c → array (p .fst) n c
      ≡ A.embed (projˣ (λ n → H n X) n d p c)
    array-projection n d (zero , p) c = sym (A.embed-cast (sym p) (lastˣ (λ n → H n X) n c))
    array-projection zero d (suc e , p) c = Empty.rec (snotz p)
    array-projection (suc n) d (suc e , p) (c , a) = array-projection n d (e , cong predℕ p) c

  native : ∀ n d (p : d ≤ n) x → read (p .fst) (B.embed x)
    ≡ A.embed (coefficient n d p x)
  native n d p x = array-projection n d p (expand n x)
    ∙ sym (cong A.embed (boundedˣ-β (λ n → H n X , zeroH n) n (expand n x) d p))

  square : ∀ m r → r ≤ m → ∀ e → e + (m + r) ≡ m +' m
    → (x : H m X) → read e (B.embed (T m x)) ≡ A.embed (Square.square m r x)
  square m r small e degree x = native (m +' m) (m + r) (e , degree) (T m x)
    ∙ cong A.embed (Square.Total.coefficient-square X m x r small (e , degree))
