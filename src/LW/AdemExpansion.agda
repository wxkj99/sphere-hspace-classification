{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemExpansion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ)
open import LW.CohBase
open import LW.CohFinite
open import LW.CohKunneth
open import LW.Steenrod.SumTemp2 using (projˣ ; lastˣ)
open import LW.Steenrod.Base using (SqIneq)
open import LW.AdemHorner
open import LW.AdemParameters
open PlusBis

private
  variable
    ℓ : Level
    W : Type ℓ

lookupClass : (d gap : ℕ) → Coeffsˣ (gap + d) W → H d W
lookupClass {W = W} d zero c = lastˣ (λ d → H d W) d c
lookupClass {W = W} d (suc gap) c = lookupClass {W = W} d gap (fst c)

opaque
  proj-lookup : (d gap : ℕ) (c : Coeffsˣ (gap + d) W)
    → projˣ (λ d → H d W) (gap + d) d (gap , refl) c ≡ lookupClass d gap c
  proj-lookup {W = W} d zero c = transportRefl (lastˣ (λ d → H d W) d c)
  proj-lookup {W = W} d (suc gap) (c , a) = proj-lookup {W = W} d gap c

  lookup-coefficient : (d gap : ℕ) (y : H (gap + d) (RP × W))
    → coefficient (gap + d) d (gap , refl) y
      ≡ lookupClass d gap (Iso.fun (Kunnethˣ (gap + d) W) y)
  lookup-coefficient {W = W} d gap y =
    boundedˣ-β (λ d → H d W , 0ₕ d) (gap + d) (Iso.fun (Kunnethˣ (gap + d) W) y) d (gap , refl)
    ∙ proj-lookup d gap (Iso.fun (Kunnethˣ (gap + d) W) y)

  square-coefficient : (n i : ℕ) (p : i ≤ n) (q : (i +' n) ≤ (n +' n)) (y : H n W)
    → coefficient (n +' n) (i +' n) q (T n y) ≡ SqH n i p y
  square-coefficient n i p q y =
    cong (λ q → coefficient (n +' n) (i +' n) q (T n y)) (isProp≤ q (SqIneq n i p))
    ∙ T-coefficient n i p y

module Expansion {ℓ : Level} (V : Vanishing ℓ) (Z₁ : ZeroOne ℓ) (Add : Additive ℓ) where
  private
    variable
      Y : Type ℓ

  squares1 : (y : H 1 Y) → Coeffsˣ 2 Y
  squares1 y = ((0ₕ 0 , SqH 1 0 (1 , refl) y) , SqH 1 1 (0 , refl) y)

  opaque
    squares1-coefficients : (y : H 1 Y)
      → Iso.fun (Kunnethˣ 2 Y) (T 1 y) ≡ squares1 y
    squares1-coefficients y i = (((sym (lookup-coefficient 0 2 (T 1 y)) ∙ V 1 0 (2 , refl) (0 , refl) y) i , (sym (lookup-coefficient 1 1 (T 1 y)) ∙ square-coefficient 1 0 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 2 0 (T 1 y)) ∙ square-coefficient 1 1 (0 , refl) (0 , refl) y) i)

    expansion1 : (y : H 1 Y) → T 1 y ≡ eval 2 (squares1 y)
    expansion1 {Y = Y} y = sym (Iso.ret (Kunnethˣ 2 Y) (T 1 y))
      ∙ cong (Iso.inv (Kunnethˣ 2 Y)) (squares1-coefficients y)
      ∙ sym (eval-inverse 2 (squares1 y))

  squares6 : (y : H 6 Y) → Coeffsˣ 12 Y
  squares6 y = ((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , SqH 6 0 (6 , refl) y) , SqH 6 1 (5 , refl) y) , SqH 6 2 (4 , refl) y) , SqH 6 3 (3 , refl) y) , SqH 6 4 (2 , refl) y) , SqH 6 5 (1 , refl) y) , SqH 6 6 (0 , refl) y)

  opaque
    squares6-coefficients : (y : H 6 Y)
      → Iso.fun (Kunnethˣ 12 Y) (T 6 y) ≡ squares6 y
    squares6-coefficients y i = (((((((((((((sym (lookup-coefficient 0 12 (T 6 y)) ∙ V 6 0 (12 , refl) (5 , refl) y) i , (sym (lookup-coefficient 1 11 (T 6 y)) ∙ V 6 1 (11 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 2 10 (T 6 y)) ∙ V 6 2 (10 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 3 9 (T 6 y)) ∙ V 6 3 (9 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 4 8 (T 6 y)) ∙ V 6 4 (8 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 5 7 (T 6 y)) ∙ V 6 5 (7 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 6 6 (T 6 y)) ∙ square-coefficient 6 0 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 7 5 (T 6 y)) ∙ square-coefficient 6 1 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 8 4 (T 6 y)) ∙ square-coefficient 6 2 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 9 3 (T 6 y)) ∙ square-coefficient 6 3 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 10 2 (T 6 y)) ∙ square-coefficient 6 4 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 11 1 (T 6 y)) ∙ square-coefficient 6 5 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 12 0 (T 6 y)) ∙ square-coefficient 6 6 (0 , refl) (0 , refl) y) i)

    expansion6 : (y : H 6 Y) → T 6 y ≡ eval 12 (squares6 y)
    expansion6 {Y = Y} y = sym (Iso.ret (Kunnethˣ 12 Y) (T 6 y))
      ∙ cong (Iso.inv (Kunnethˣ 12 Y)) (squares6-coefficients y)
      ∙ sym (eval-inverse 12 (squares6 y))

  squares7 : (y : H 7 Y) → Coeffsˣ 14 Y
  squares7 y = ((((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , 0ₕ 6) , SqH 7 0 (7 , refl) y) , SqH 7 1 (6 , refl) y) , SqH 7 2 (5 , refl) y) , SqH 7 3 (4 , refl) y) , SqH 7 4 (3 , refl) y) , SqH 7 5 (2 , refl) y) , SqH 7 6 (1 , refl) y) , SqH 7 7 (0 , refl) y)

  opaque
    squares7-coefficients : (y : H 7 Y)
      → Iso.fun (Kunnethˣ 14 Y) (T 7 y) ≡ squares7 y
    squares7-coefficients y i = (((((((((((((((sym (lookup-coefficient 0 14 (T 7 y)) ∙ V 7 0 (14 , refl) (6 , refl) y) i , (sym (lookup-coefficient 1 13 (T 7 y)) ∙ V 7 1 (13 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 2 12 (T 7 y)) ∙ V 7 2 (12 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 3 11 (T 7 y)) ∙ V 7 3 (11 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 4 10 (T 7 y)) ∙ V 7 4 (10 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 5 9 (T 7 y)) ∙ V 7 5 (9 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 6 8 (T 7 y)) ∙ V 7 6 (8 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 7 7 (T 7 y)) ∙ square-coefficient 7 0 (7 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 8 6 (T 7 y)) ∙ square-coefficient 7 1 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 9 5 (T 7 y)) ∙ square-coefficient 7 2 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 10 4 (T 7 y)) ∙ square-coefficient 7 3 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 11 3 (T 7 y)) ∙ square-coefficient 7 4 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 12 2 (T 7 y)) ∙ square-coefficient 7 5 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 13 1 (T 7 y)) ∙ square-coefficient 7 6 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 14 0 (T 7 y)) ∙ square-coefficient 7 7 (0 , refl) (0 , refl) y) i)

    expansion7 : (y : H 7 Y) → T 7 y ≡ eval 14 (squares7 y)
    expansion7 {Y = Y} y = sym (Iso.ret (Kunnethˣ 14 Y) (T 7 y))
      ∙ cong (Iso.inv (Kunnethˣ 14 Y)) (squares7-coefficients y)
      ∙ sym (eval-inverse 14 (squares7 y))

    squares7-add : (y z : H 7 Y)
      → squares7 (y +[ 7 ]ₕ z) ≡ plusCoeffs 14 (squares7 y) (squares7 z)
    squares7-add y z i = (((((((((((((((sym (rUnitₕ 0 (0ₕ 0))) i , (sym (rUnitₕ 1 (0ₕ 1))) i) , (sym (rUnitₕ 2 (0ₕ 2))) i) , (sym (rUnitₕ 3 (0ₕ 3))) i) , (sym (rUnitₕ 4 (0ₕ 4))) i) , (sym (rUnitₕ 5 (0ₕ 5))) i) , (sym (rUnitₕ 6 (0ₕ 6))) i) , (Add 7 0 (7 , refl) y z) i) , (Add 7 1 (6 , refl) y z) i) , (Add 7 2 (5 , refl) y z) i) , (Add 7 3 (4 , refl) y z) i) , (Add 7 4 (3 , refl) y z) i) , (Add 7 5 (2 , refl) y z) i) , (Add 7 6 (1 , refl) y z) i) , (Add 7 7 (0 , refl) y z) i)

    T-add7 : (y z : H 7 Y)
      → T 7 (y +[ 7 ]ₕ z) ≡ (T 7 y +[ 14 ]ₕ T 7 z)
    T-add7 y z = expansion7 (y +[ 7 ]ₕ z)
      ∙ cong (eval 14) (squares7-add y z)
      ∙ eval-add 14 (squares7 y) (squares7 z)
      ∙ cong₂ _+ₕ_ (sym (expansion7 y)) (sym (expansion7 z))

  squares8 : (y : H 8 Y) → Coeffsˣ 16 Y
  squares8 y = ((((((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , 0ₕ 6) , 0ₕ 7) , SqH 8 0 (8 , refl) y) , SqH 8 1 (7 , refl) y) , SqH 8 2 (6 , refl) y) , SqH 8 3 (5 , refl) y) , SqH 8 4 (4 , refl) y) , SqH 8 5 (3 , refl) y) , SqH 8 6 (2 , refl) y) , SqH 8 7 (1 , refl) y) , SqH 8 8 (0 , refl) y)

  opaque
    squares8-coefficients : (y : H 8 Y)
      → Iso.fun (Kunnethˣ 16 Y) (T 8 y) ≡ squares8 y
    squares8-coefficients y i = (((((((((((((((((sym (lookup-coefficient 0 16 (T 8 y)) ∙ V 8 0 (16 , refl) (7 , refl) y) i , (sym (lookup-coefficient 1 15 (T 8 y)) ∙ V 8 1 (15 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 2 14 (T 8 y)) ∙ V 8 2 (14 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 3 13 (T 8 y)) ∙ V 8 3 (13 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 4 12 (T 8 y)) ∙ V 8 4 (12 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 5 11 (T 8 y)) ∙ V 8 5 (11 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 6 10 (T 8 y)) ∙ V 8 6 (10 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 7 9 (T 8 y)) ∙ V 8 7 (9 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 8 8 (T 8 y)) ∙ square-coefficient 8 0 (8 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 9 7 (T 8 y)) ∙ square-coefficient 8 1 (7 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 10 6 (T 8 y)) ∙ square-coefficient 8 2 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 11 5 (T 8 y)) ∙ square-coefficient 8 3 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 12 4 (T 8 y)) ∙ square-coefficient 8 4 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 13 3 (T 8 y)) ∙ square-coefficient 8 5 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 14 2 (T 8 y)) ∙ square-coefficient 8 6 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 15 1 (T 8 y)) ∙ square-coefficient 8 7 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 16 0 (T 8 y)) ∙ square-coefficient 8 8 (0 , refl) (0 , refl) y) i)

    expansion8 : (y : H 8 Y) → T 8 y ≡ eval 16 (squares8 y)
    expansion8 {Y = Y} y = sym (Iso.ret (Kunnethˣ 16 Y) (T 8 y))
      ∙ cong (Iso.inv (Kunnethˣ 16 Y)) (squares8-coefficients y)
      ∙ sym (eval-inverse 16 (squares8 y))

    squares8-add : (y z : H 8 Y)
      → squares8 (y +[ 8 ]ₕ z) ≡ plusCoeffs 16 (squares8 y) (squares8 z)
    squares8-add y z i = (((((((((((((((((sym (rUnitₕ 0 (0ₕ 0))) i , (sym (rUnitₕ 1 (0ₕ 1))) i) , (sym (rUnitₕ 2 (0ₕ 2))) i) , (sym (rUnitₕ 3 (0ₕ 3))) i) , (sym (rUnitₕ 4 (0ₕ 4))) i) , (sym (rUnitₕ 5 (0ₕ 5))) i) , (sym (rUnitₕ 6 (0ₕ 6))) i) , (sym (rUnitₕ 7 (0ₕ 7))) i) , (Add 8 0 (8 , refl) y z) i) , (Add 8 1 (7 , refl) y z) i) , (Add 8 2 (6 , refl) y z) i) , (Add 8 3 (5 , refl) y z) i) , (Add 8 4 (4 , refl) y z) i) , (Add 8 5 (3 , refl) y z) i) , (Add 8 6 (2 , refl) y z) i) , (Add 8 7 (1 , refl) y z) i) , (Add 8 8 (0 , refl) y z) i)

    T-add8 : (y z : H 8 Y)
      → T 8 (y +[ 8 ]ₕ z) ≡ (T 8 y +[ 16 ]ₕ T 8 z)
    T-add8 y z = expansion8 (y +[ 8 ]ₕ z)
      ∙ cong (eval 16) (squares8-add y z)
      ∙ eval-add 16 (squares8 y) (squares8 z)
      ∙ cong₂ _+ₕ_ (sym (expansion8 y)) (sym (expansion8 z))

  squares9 : (y : H 9 Y) → Coeffsˣ 18 Y
  squares9 y = ((((((((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , 0ₕ 6) , 0ₕ 7) , 0ₕ 8) , SqH 9 0 (9 , refl) y) , SqH 9 1 (8 , refl) y) , SqH 9 2 (7 , refl) y) , SqH 9 3 (6 , refl) y) , SqH 9 4 (5 , refl) y) , SqH 9 5 (4 , refl) y) , SqH 9 6 (3 , refl) y) , SqH 9 7 (2 , refl) y) , SqH 9 8 (1 , refl) y) , SqH 9 9 (0 , refl) y)

  opaque
    squares9-coefficients : (y : H 9 Y)
      → Iso.fun (Kunnethˣ 18 Y) (T 9 y) ≡ squares9 y
    squares9-coefficients y i = (((((((((((((((((((sym (lookup-coefficient 0 18 (T 9 y)) ∙ V 9 0 (18 , refl) (8 , refl) y) i , (sym (lookup-coefficient 1 17 (T 9 y)) ∙ V 9 1 (17 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 2 16 (T 9 y)) ∙ V 9 2 (16 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 3 15 (T 9 y)) ∙ V 9 3 (15 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 4 14 (T 9 y)) ∙ V 9 4 (14 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 5 13 (T 9 y)) ∙ V 9 5 (13 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 6 12 (T 9 y)) ∙ V 9 6 (12 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 7 11 (T 9 y)) ∙ V 9 7 (11 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 8 10 (T 9 y)) ∙ V 9 8 (10 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 9 9 (T 9 y)) ∙ square-coefficient 9 0 (9 , refl) (9 , refl) y) i) , (sym (lookup-coefficient 10 8 (T 9 y)) ∙ square-coefficient 9 1 (8 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 11 7 (T 9 y)) ∙ square-coefficient 9 2 (7 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 12 6 (T 9 y)) ∙ square-coefficient 9 3 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 13 5 (T 9 y)) ∙ square-coefficient 9 4 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 14 4 (T 9 y)) ∙ square-coefficient 9 5 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 15 3 (T 9 y)) ∙ square-coefficient 9 6 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 16 2 (T 9 y)) ∙ square-coefficient 9 7 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 17 1 (T 9 y)) ∙ square-coefficient 9 8 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 18 0 (T 9 y)) ∙ square-coefficient 9 9 (0 , refl) (0 , refl) y) i)

    expansion9 : (y : H 9 Y) → T 9 y ≡ eval 18 (squares9 y)
    expansion9 {Y = Y} y = sym (Iso.ret (Kunnethˣ 18 Y) (T 9 y))
      ∙ cong (Iso.inv (Kunnethˣ 18 Y)) (squares9-coefficients y)
      ∙ sym (eval-inverse 18 (squares9 y))

    squares9-add : (y z : H 9 Y)
      → squares9 (y +[ 9 ]ₕ z) ≡ plusCoeffs 18 (squares9 y) (squares9 z)
    squares9-add y z i = (((((((((((((((((((sym (rUnitₕ 0 (0ₕ 0))) i , (sym (rUnitₕ 1 (0ₕ 1))) i) , (sym (rUnitₕ 2 (0ₕ 2))) i) , (sym (rUnitₕ 3 (0ₕ 3))) i) , (sym (rUnitₕ 4 (0ₕ 4))) i) , (sym (rUnitₕ 5 (0ₕ 5))) i) , (sym (rUnitₕ 6 (0ₕ 6))) i) , (sym (rUnitₕ 7 (0ₕ 7))) i) , (sym (rUnitₕ 8 (0ₕ 8))) i) , (Add 9 0 (9 , refl) y z) i) , (Add 9 1 (8 , refl) y z) i) , (Add 9 2 (7 , refl) y z) i) , (Add 9 3 (6 , refl) y z) i) , (Add 9 4 (5 , refl) y z) i) , (Add 9 5 (4 , refl) y z) i) , (Add 9 6 (3 , refl) y z) i) , (Add 9 7 (2 , refl) y z) i) , (Add 9 8 (1 , refl) y z) i) , (Add 9 9 (0 , refl) y z) i)

    T-add9 : (y z : H 9 Y)
      → T 9 (y +[ 9 ]ₕ z) ≡ (T 9 y +[ 18 ]ₕ T 9 z)
    T-add9 y z = expansion9 (y +[ 9 ]ₕ z)
      ∙ cong (eval 18) (squares9-add y z)
      ∙ eval-add 18 (squares9 y) (squares9 z)
      ∙ cong₂ _+ₕ_ (sym (expansion9 y)) (sym (expansion9 z))

  squares10 : (y : H 10 Y) → Coeffsˣ 20 Y
  squares10 y = ((((((((((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , 0ₕ 6) , 0ₕ 7) , 0ₕ 8) , 0ₕ 9) , SqH 10 0 (10 , refl) y) , SqH 10 1 (9 , refl) y) , SqH 10 2 (8 , refl) y) , SqH 10 3 (7 , refl) y) , SqH 10 4 (6 , refl) y) , SqH 10 5 (5 , refl) y) , SqH 10 6 (4 , refl) y) , SqH 10 7 (3 , refl) y) , SqH 10 8 (2 , refl) y) , SqH 10 9 (1 , refl) y) , SqH 10 10 (0 , refl) y)

  opaque
    squares10-coefficients : (y : H 10 Y)
      → Iso.fun (Kunnethˣ 20 Y) (T 10 y) ≡ squares10 y
    squares10-coefficients y i = (((((((((((((((((((((sym (lookup-coefficient 0 20 (T 10 y)) ∙ V 10 0 (20 , refl) (9 , refl) y) i , (sym (lookup-coefficient 1 19 (T 10 y)) ∙ V 10 1 (19 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 2 18 (T 10 y)) ∙ V 10 2 (18 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 3 17 (T 10 y)) ∙ V 10 3 (17 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 4 16 (T 10 y)) ∙ V 10 4 (16 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 5 15 (T 10 y)) ∙ V 10 5 (15 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 6 14 (T 10 y)) ∙ V 10 6 (14 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 7 13 (T 10 y)) ∙ V 10 7 (13 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 8 12 (T 10 y)) ∙ V 10 8 (12 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 9 11 (T 10 y)) ∙ V 10 9 (11 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 10 10 (T 10 y)) ∙ square-coefficient 10 0 (10 , refl) (10 , refl) y) i) , (sym (lookup-coefficient 11 9 (T 10 y)) ∙ square-coefficient 10 1 (9 , refl) (9 , refl) y) i) , (sym (lookup-coefficient 12 8 (T 10 y)) ∙ square-coefficient 10 2 (8 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 13 7 (T 10 y)) ∙ square-coefficient 10 3 (7 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 14 6 (T 10 y)) ∙ square-coefficient 10 4 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 15 5 (T 10 y)) ∙ square-coefficient 10 5 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 16 4 (T 10 y)) ∙ square-coefficient 10 6 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 17 3 (T 10 y)) ∙ square-coefficient 10 7 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 18 2 (T 10 y)) ∙ square-coefficient 10 8 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 19 1 (T 10 y)) ∙ square-coefficient 10 9 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 20 0 (T 10 y)) ∙ square-coefficient 10 10 (0 , refl) (0 , refl) y) i)

    expansion10 : (y : H 10 Y) → T 10 y ≡ eval 20 (squares10 y)
    expansion10 {Y = Y} y = sym (Iso.ret (Kunnethˣ 20 Y) (T 10 y))
      ∙ cong (Iso.inv (Kunnethˣ 20 Y)) (squares10-coefficients y)
      ∙ sym (eval-inverse 20 (squares10 y))

    squares10-add : (y z : H 10 Y)
      → squares10 (y +[ 10 ]ₕ z) ≡ plusCoeffs 20 (squares10 y) (squares10 z)
    squares10-add y z i = (((((((((((((((((((((sym (rUnitₕ 0 (0ₕ 0))) i , (sym (rUnitₕ 1 (0ₕ 1))) i) , (sym (rUnitₕ 2 (0ₕ 2))) i) , (sym (rUnitₕ 3 (0ₕ 3))) i) , (sym (rUnitₕ 4 (0ₕ 4))) i) , (sym (rUnitₕ 5 (0ₕ 5))) i) , (sym (rUnitₕ 6 (0ₕ 6))) i) , (sym (rUnitₕ 7 (0ₕ 7))) i) , (sym (rUnitₕ 8 (0ₕ 8))) i) , (sym (rUnitₕ 9 (0ₕ 9))) i) , (Add 10 0 (10 , refl) y z) i) , (Add 10 1 (9 , refl) y z) i) , (Add 10 2 (8 , refl) y z) i) , (Add 10 3 (7 , refl) y z) i) , (Add 10 4 (6 , refl) y z) i) , (Add 10 5 (5 , refl) y z) i) , (Add 10 6 (4 , refl) y z) i) , (Add 10 7 (3 , refl) y z) i) , (Add 10 8 (2 , refl) y z) i) , (Add 10 9 (1 , refl) y z) i) , (Add 10 10 (0 , refl) y z) i)

    T-add10 : (y z : H 10 Y)
      → T 10 (y +[ 10 ]ₕ z) ≡ (T 10 y +[ 20 ]ₕ T 10 z)
    T-add10 y z = expansion10 (y +[ 10 ]ₕ z)
      ∙ cong (eval 20) (squares10-add y z)
      ∙ eval-add 20 (squares10 y) (squares10 z)
      ∙ cong₂ _+ₕ_ (sym (expansion10 y)) (sym (expansion10 z))

  squares11 : (y : H 11 Y) → Coeffsˣ 22 Y
  squares11 y = ((((((((((((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , 0ₕ 6) , 0ₕ 7) , 0ₕ 8) , 0ₕ 9) , 0ₕ 10) , SqH 11 0 (11 , refl) y) , SqH 11 1 (10 , refl) y) , SqH 11 2 (9 , refl) y) , SqH 11 3 (8 , refl) y) , SqH 11 4 (7 , refl) y) , SqH 11 5 (6 , refl) y) , SqH 11 6 (5 , refl) y) , SqH 11 7 (4 , refl) y) , SqH 11 8 (3 , refl) y) , SqH 11 9 (2 , refl) y) , SqH 11 10 (1 , refl) y) , SqH 11 11 (0 , refl) y)

  opaque
    squares11-coefficients : (y : H 11 Y)
      → Iso.fun (Kunnethˣ 22 Y) (T 11 y) ≡ squares11 y
    squares11-coefficients y i = (((((((((((((((((((((((sym (lookup-coefficient 0 22 (T 11 y)) ∙ V 11 0 (22 , refl) (10 , refl) y) i , (sym (lookup-coefficient 1 21 (T 11 y)) ∙ V 11 1 (21 , refl) (9 , refl) y) i) , (sym (lookup-coefficient 2 20 (T 11 y)) ∙ V 11 2 (20 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 3 19 (T 11 y)) ∙ V 11 3 (19 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 4 18 (T 11 y)) ∙ V 11 4 (18 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 5 17 (T 11 y)) ∙ V 11 5 (17 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 6 16 (T 11 y)) ∙ V 11 6 (16 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 7 15 (T 11 y)) ∙ V 11 7 (15 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 8 14 (T 11 y)) ∙ V 11 8 (14 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 9 13 (T 11 y)) ∙ V 11 9 (13 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 10 12 (T 11 y)) ∙ V 11 10 (12 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 11 11 (T 11 y)) ∙ square-coefficient 11 0 (11 , refl) (11 , refl) y) i) , (sym (lookup-coefficient 12 10 (T 11 y)) ∙ square-coefficient 11 1 (10 , refl) (10 , refl) y) i) , (sym (lookup-coefficient 13 9 (T 11 y)) ∙ square-coefficient 11 2 (9 , refl) (9 , refl) y) i) , (sym (lookup-coefficient 14 8 (T 11 y)) ∙ square-coefficient 11 3 (8 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 15 7 (T 11 y)) ∙ square-coefficient 11 4 (7 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 16 6 (T 11 y)) ∙ square-coefficient 11 5 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 17 5 (T 11 y)) ∙ square-coefficient 11 6 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 18 4 (T 11 y)) ∙ square-coefficient 11 7 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 19 3 (T 11 y)) ∙ square-coefficient 11 8 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 20 2 (T 11 y)) ∙ square-coefficient 11 9 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 21 1 (T 11 y)) ∙ square-coefficient 11 10 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 22 0 (T 11 y)) ∙ square-coefficient 11 11 (0 , refl) (0 , refl) y) i)

    expansion11 : (y : H 11 Y) → T 11 y ≡ eval 22 (squares11 y)
    expansion11 {Y = Y} y = sym (Iso.ret (Kunnethˣ 22 Y) (T 11 y))
      ∙ cong (Iso.inv (Kunnethˣ 22 Y)) (squares11-coefficients y)
      ∙ sym (eval-inverse 22 (squares11 y))

    squares11-add : (y z : H 11 Y)
      → squares11 (y +[ 11 ]ₕ z) ≡ plusCoeffs 22 (squares11 y) (squares11 z)
    squares11-add y z i = (((((((((((((((((((((((sym (rUnitₕ 0 (0ₕ 0))) i , (sym (rUnitₕ 1 (0ₕ 1))) i) , (sym (rUnitₕ 2 (0ₕ 2))) i) , (sym (rUnitₕ 3 (0ₕ 3))) i) , (sym (rUnitₕ 4 (0ₕ 4))) i) , (sym (rUnitₕ 5 (0ₕ 5))) i) , (sym (rUnitₕ 6 (0ₕ 6))) i) , (sym (rUnitₕ 7 (0ₕ 7))) i) , (sym (rUnitₕ 8 (0ₕ 8))) i) , (sym (rUnitₕ 9 (0ₕ 9))) i) , (sym (rUnitₕ 10 (0ₕ 10))) i) , (Add 11 0 (11 , refl) y z) i) , (Add 11 1 (10 , refl) y z) i) , (Add 11 2 (9 , refl) y z) i) , (Add 11 3 (8 , refl) y z) i) , (Add 11 4 (7 , refl) y z) i) , (Add 11 5 (6 , refl) y z) i) , (Add 11 6 (5 , refl) y z) i) , (Add 11 7 (4 , refl) y z) i) , (Add 11 8 (3 , refl) y z) i) , (Add 11 9 (2 , refl) y z) i) , (Add 11 10 (1 , refl) y z) i) , (Add 11 11 (0 , refl) y z) i)

    T-add11 : (y z : H 11 Y)
      → T 11 (y +[ 11 ]ₕ z) ≡ (T 11 y +[ 22 ]ₕ T 11 z)
    T-add11 y z = expansion11 (y +[ 11 ]ₕ z)
      ∙ cong (eval 22) (squares11-add y z)
      ∙ eval-add 22 (squares11 y) (squares11 z)
      ∙ cong₂ _+ₕ_ (sym (expansion11 y)) (sym (expansion11 z))

  squares12 : (y : H 12 Y) → Coeffsˣ 24 Y
  squares12 y = ((((((((((((((((((((((((0ₕ 0 , 0ₕ 1) , 0ₕ 2) , 0ₕ 3) , 0ₕ 4) , 0ₕ 5) , 0ₕ 6) , 0ₕ 7) , 0ₕ 8) , 0ₕ 9) , 0ₕ 10) , 0ₕ 11) , SqH 12 0 (12 , refl) y) , SqH 12 1 (11 , refl) y) , SqH 12 2 (10 , refl) y) , SqH 12 3 (9 , refl) y) , SqH 12 4 (8 , refl) y) , SqH 12 5 (7 , refl) y) , SqH 12 6 (6 , refl) y) , SqH 12 7 (5 , refl) y) , SqH 12 8 (4 , refl) y) , SqH 12 9 (3 , refl) y) , SqH 12 10 (2 , refl) y) , SqH 12 11 (1 , refl) y) , SqH 12 12 (0 , refl) y)

  opaque
    squares12-coefficients : (y : H 12 Y)
      → Iso.fun (Kunnethˣ 24 Y) (T 12 y) ≡ squares12 y
    squares12-coefficients y i = (((((((((((((((((((((((((sym (lookup-coefficient 0 24 (T 12 y)) ∙ V 12 0 (24 , refl) (11 , refl) y) i , (sym (lookup-coefficient 1 23 (T 12 y)) ∙ V 12 1 (23 , refl) (10 , refl) y) i) , (sym (lookup-coefficient 2 22 (T 12 y)) ∙ V 12 2 (22 , refl) (9 , refl) y) i) , (sym (lookup-coefficient 3 21 (T 12 y)) ∙ V 12 3 (21 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 4 20 (T 12 y)) ∙ V 12 4 (20 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 5 19 (T 12 y)) ∙ V 12 5 (19 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 6 18 (T 12 y)) ∙ V 12 6 (18 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 7 17 (T 12 y)) ∙ V 12 7 (17 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 8 16 (T 12 y)) ∙ V 12 8 (16 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 9 15 (T 12 y)) ∙ V 12 9 (15 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 10 14 (T 12 y)) ∙ V 12 10 (14 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 11 13 (T 12 y)) ∙ V 12 11 (13 , refl) (0 , refl) y) i) , (sym (lookup-coefficient 12 12 (T 12 y)) ∙ square-coefficient 12 0 (12 , refl) (12 , refl) y) i) , (sym (lookup-coefficient 13 11 (T 12 y)) ∙ square-coefficient 12 1 (11 , refl) (11 , refl) y) i) , (sym (lookup-coefficient 14 10 (T 12 y)) ∙ square-coefficient 12 2 (10 , refl) (10 , refl) y) i) , (sym (lookup-coefficient 15 9 (T 12 y)) ∙ square-coefficient 12 3 (9 , refl) (9 , refl) y) i) , (sym (lookup-coefficient 16 8 (T 12 y)) ∙ square-coefficient 12 4 (8 , refl) (8 , refl) y) i) , (sym (lookup-coefficient 17 7 (T 12 y)) ∙ square-coefficient 12 5 (7 , refl) (7 , refl) y) i) , (sym (lookup-coefficient 18 6 (T 12 y)) ∙ square-coefficient 12 6 (6 , refl) (6 , refl) y) i) , (sym (lookup-coefficient 19 5 (T 12 y)) ∙ square-coefficient 12 7 (5 , refl) (5 , refl) y) i) , (sym (lookup-coefficient 20 4 (T 12 y)) ∙ square-coefficient 12 8 (4 , refl) (4 , refl) y) i) , (sym (lookup-coefficient 21 3 (T 12 y)) ∙ square-coefficient 12 9 (3 , refl) (3 , refl) y) i) , (sym (lookup-coefficient 22 2 (T 12 y)) ∙ square-coefficient 12 10 (2 , refl) (2 , refl) y) i) , (sym (lookup-coefficient 23 1 (T 12 y)) ∙ square-coefficient 12 11 (1 , refl) (1 , refl) y) i) , (sym (lookup-coefficient 24 0 (T 12 y)) ∙ square-coefficient 12 12 (0 , refl) (0 , refl) y) i)

    expansion12 : (y : H 12 Y) → T 12 y ≡ eval 24 (squares12 y)
    expansion12 {Y = Y} y = sym (Iso.ret (Kunnethˣ 24 Y) (T 12 y))
      ∙ cong (Iso.inv (Kunnethˣ 24 Y)) (squares12-coefficients y)
      ∙ sym (eval-inverse 24 (squares12 y))

    squares12-add : (y z : H 12 Y)
      → squares12 (y +[ 12 ]ₕ z) ≡ plusCoeffs 24 (squares12 y) (squares12 z)
    squares12-add y z i = (((((((((((((((((((((((((sym (rUnitₕ 0 (0ₕ 0))) i , (sym (rUnitₕ 1 (0ₕ 1))) i) , (sym (rUnitₕ 2 (0ₕ 2))) i) , (sym (rUnitₕ 3 (0ₕ 3))) i) , (sym (rUnitₕ 4 (0ₕ 4))) i) , (sym (rUnitₕ 5 (0ₕ 5))) i) , (sym (rUnitₕ 6 (0ₕ 6))) i) , (sym (rUnitₕ 7 (0ₕ 7))) i) , (sym (rUnitₕ 8 (0ₕ 8))) i) , (sym (rUnitₕ 9 (0ₕ 9))) i) , (sym (rUnitₕ 10 (0ₕ 10))) i) , (sym (rUnitₕ 11 (0ₕ 11))) i) , (Add 12 0 (12 , refl) y z) i) , (Add 12 1 (11 , refl) y z) i) , (Add 12 2 (10 , refl) y z) i) , (Add 12 3 (9 , refl) y z) i) , (Add 12 4 (8 , refl) y z) i) , (Add 12 5 (7 , refl) y z) i) , (Add 12 6 (6 , refl) y z) i) , (Add 12 7 (5 , refl) y z) i) , (Add 12 8 (4 , refl) y z) i) , (Add 12 9 (3 , refl) y z) i) , (Add 12 10 (2 , refl) y z) i) , (Add 12 11 (1 , refl) y z) i) , (Add 12 12 (0 , refl) y z) i)

    T-add12 : (y z : H 12 Y)
      → T 12 (y +[ 12 ]ₕ z) ≡ (T 12 y +[ 24 ]ₕ T 12 z)
    T-add12 y z = expansion12 (y +[ 12 ]ₕ z)
      ∙ cong (eval 24) (squares12-add y z)
      ∙ eval-add 24 (squares12 y) (squares12 z)
      ∙ cong₂ _+ₕ_ (sym (expansion12 y)) (sym (expansion12 z))

