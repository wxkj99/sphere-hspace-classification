{-# OPTIONS --safe --lossy-unification #-}
module Hopf.GeometricAdemExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Base using (move4)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
open import LW.CohKunneth using (Coeffsˣ; Kunnethˣ)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemRows using (doubleH)
open import Hopf.GeometricAdemPolynomial using (module Rows; Bits)
open import Hopf.GeometricAdemScalar using (probe)

zeroH : ∀ {X : Type} n → H n X
zeroH n = E.0ₕ n {G = ℤ/2}
plus : ∀ {X : Type} n → H n X → H n X → H n X
plus n = E._+ₕ_ {n = n} {G = ℤ/2}

Index = ℕ × ℕ
U V : Index → Index
U (p , e) = suc p , e
V (p , e) = p , suc e

-- Extend a family of linear tests from W to RP × W using the actual
-- Künneth isomorphism. The two coordinates count factors of u and v.
module Tests (X : Type) (D : ℕ) where
  open Rows {X} D hiding (V)
  record Test (W : Type) : Type where
    field
      run : ∀ n → Index → H n W → H D X
      linear : ∀ n i a b → run n i (plus n a b) ≡ run n i a ⊞ run n i b
      pascal : ∀ n i a → run n (V i) a ≡ run n i a ⊞ run n (U i) a

    null : ∀ n i → run n i (zeroH n) ≡ z
    null n i = cong (run n i) (sym (E.lUnitₕ n (zeroH n)))
      ∙ linear n i _ _ ∙ doubleH D (run n i (zeroH n))
  open Test

  shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
  shuffle a b c d = move4 a b c d _⊞_ (E.assocₕ D) (E.commₕ D)

  module Base (f : Bits) where
    at : ∀ n → Index → H n X → H D X
    at n (p , e) a with discreteℕ n D
    ... | no _ = z
    ... | yes t = scale (probe f p e) (subst (λ k → H k X) t a)

    hit : ∀ n (t : n ≡ D) p e a → at n (p , e) a ≡ scale (probe f p e) (subst (λ k → H k X) t a)
    hit n t p e a with discreteℕ n D
    ... | yes s = cong (λ r → scale (probe f p e) (subst (λ k → H k X) r a)) (isSetℕ _ _ s t)
    ... | no ne = Empty.rec (ne t)

    miss : ∀ n → ¬ (n ≡ D) → ∀ i a → at n i a ≡ z
    miss n ne (p , e) a with discreteℕ n D
    ... | yes t = Empty.rec (ne t)
    ... | no _ = refl

    scale+ : ∀ a b x → scale (a ⊕ b) x ≡ scale a x ⊞ scale b x
    scale+ false b x = sym (E.lUnitₕ D (scale b x))
    scale+ true false x = sym (E.rUnitₕ D x)
    scale+ true true x = sym (doubleH D x)

    base : Test X
    run base = at
    linear base n (p , e) a b with discreteℕ n D
    ... | no _ = sym (E.lUnitₕ D z)
    ... | yes t with probe f p e
    ...   | false = sym (E.lUnitₕ D z)
    ...   | true = fromPathP (λ j → plus (t j) (subst-filler (λ k → H k X) t a j)
                                                  (subst-filler (λ k → H k X) t b j))
    pascal base n (p , e) a with discreteℕ n D
    ... | no _ = sym (E.lUnitₕ D z)
    ... | yes t = scale+ (probe f p e) (probe f (suc p) e) (subst (λ k → H k X) t a)

  module Extend {W : Type} (A : Test W) (s : Index → Index)
                (su : ∀ i → s (U i) ≡ U (s i)) (sv : ∀ i → s (V i) ≡ V (s i)) where

    coeff : ∀ n → Index → Coeffsˣ n W → H D X
    coeff zero i a = run A 0 i a
    coeff (suc n) i (c , a) = coeff n (s i) c ⊞ run A (suc n) i a

    expand : ∀ n → H n (RP × W) → Coeffsˣ n W
    expand n = Iso.fun (Kunnethˣ n W)

    opaque
      retract : ∀ n a → eval {W = W} n (expand n a) ≡ a
      retract n a = eval-inverse n (expand n a) ∙ Iso.ret (Kunnethˣ n W) a
      section : ∀ n c → expand n (eval {W = W} n c) ≡ c
      section n c = cong (expand n) (eval-inverse {W = W} n c) ∙ Iso.sec (Kunnethˣ n W) c

      coeff+ : ∀ n i a b → coeff n i (plusCoeffs {W = W} n a b) ≡ coeff n i a ⊞ coeff n i b
      coeff+ zero i = linear A 0 i
      coeff+ (suc n) i (a , x) (b , y) =
        cong₂ _⊞_ (coeff+ n (s i) a b) (linear A (suc n) i x y)
        ∙ shuffle (coeff n (s i) a) (coeff n (s i) b) (run A (suc n) i x) (run A (suc n) i y)

      coeff0 : ∀ n i → coeff n i (zeros {W = W} n) ≡ z
      coeff0 zero i = null A 0 i
      coeff0 (suc n) i = cong₂ _⊞_ (coeff0 n (s i)) (null A (suc n) i) ∙ E.lUnitₕ D z

      coeffV : ∀ n i a → coeff n (V i) a ≡ coeff n i a ⊞ coeff n (U i) a
      coeffV zero i = pascal A 0 i
      coeffV (suc n) i (c , a) =
        cong₂ _⊞_ (cong (λ t → coeff n t c) (sv i) ∙ coeffV n (s i) c
          ∙ cong (coeff n (s i) c ⊞_) (cong (λ t → coeff n t c) (sym (su i)))) (pascal A (suc n) i a)
        ∙ shuffle (coeff n (s i) c) (coeff n (s (U i)) c) (run A (suc n) i a) (run A (suc n) (U i) a)

    ext : Test (RP × W)
    run ext n i a = coeff n i (expand n a)
    linear ext n i a b = cong (coeff n i)
      (cong (expand n) (sym (cong₂ (plus n) (retract n a) (retract n b))
        ∙ sym (eval-add n (expand n a) (expand n b)))
       ∙ section n (plusCoeffs {W = W} n (expand n a) (expand n b)))
      ∙ coeff+ n i (expand n a) (expand n b)
    pascal ext n i a = coeffV n i (expand n a)

    opaque
      constant : ∀ n i a → run ext n i (pullH n snd a) ≡ run A n i a
      constant n i a = cong (coeff n i) (cong (expand n) (sym (eval-constant n a))
        ∙ section n (constantCoeffs n a)) ∙ go n i a
        where
        go : ∀ n i a → coeff n i (constantCoeffs {W = W} n a) ≡ run A n i a
        go zero i a = refl
        go (suc n) i a = cong (_⊞ run A (suc n) i a) (coeff0 n (s i)) ∙ E.lUnitₕ D _

      shift : ∀ n i a → run ext (suc n) i (raise n uH a) ≡ run ext n (s i) a
      shift n i a = cong (coeff (suc n) i)
        (cong (expand (suc n)) (sym (cong _+0 (cong (raise n uH) (retract n a))
          ∙ E.rUnitₕ (suc n) (raise n uH a))) ∙ section (suc n) (expand n a , zeroH (suc n)))
        ∙ cong (coeff n (s i) (expand n a) ⊞_) (null A (suc n) i) ∙ E.rUnitₕ D _
        where
        _+0 : H (suc n) (RP × W) → H (suc n) (RP × W)
        x +0 = plus (suc n) x (zeroH (suc n))

      shift-inner : (a : H 1 W) (t : Index → Index) → (∀ i → t (s i) ≡ s (t i))
        → (∀ n i x → run A (suc n) i (raise n a x) ≡ run A n (t i) x)
        → ∀ n i x → run ext (suc n) i (raise n (pullH 1 snd a) x) ≡ run ext n (t i) x
      shift-inner a t comm step n i x = cong (λ y → run ext (suc n) i (raise n (pullH 1 snd a) y))
        (sym (retract n x)) ∙ loop n i (expand n x) ∙ cong (run ext n (t i)) (retract n x)
        where
        v : H 1 (RP × W)
        v = pullH {W = RP × W} 1 snd a
        loop : ∀ n i c → run ext (suc n) i (raise n v (eval {W = W} n c)) ≡ run ext n (t i) (eval n c)
        loop zero i c = cong (run ext 1 i) (sym (pull-raise 0 snd a c))
          ∙ constant 1 i _ ∙ step 0 i c ∙ sym (constant 0 (t i) c)
        loop (suc n) i (c , b) = cong (run ext (suc (suc n)) i)
          (raise-add (suc n) v (raise n uH y) (pullH (suc n) snd b))
          ∙ linear ext _ i _ _
          ∙ cong₂ _⊞_ (cong (run ext _ i) (raise-comm n v uH y)
            ∙ shift _ i _ ∙ loop n (s i) c ∙ cong (λ j → run ext n j y) (comm i)
            ∙ sym (shift n (t i) y))
            (cong (run ext _ i) (sym (pull-raise (suc n) snd a b))
            ∙ constant _ i _ ∙ step (suc n) i b ∙ sym (constant (suc n) (t i) b))
          ∙ sym (linear ext (suc n) (t i) (raise n uH y) (pullH (suc n) snd b))
          where
          y : H n (RP × W)
          y = eval {W = W} n c
