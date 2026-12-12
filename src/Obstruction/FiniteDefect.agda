{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Obstruction.FiniteDefect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq ; retEq ; secEq)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout.Base using (cfcod)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)

open import Quaternion.Instance using (K2 ; Q ; µ ; one ; µ-lUnit ; µ-rUnit ; S³')
open import Geometry.QuaternionCoordinates
  using (rightEquiv ; leftEquiv ; FreeEnd ; freeEndEquiv ; E ; ι)
open import Reduction.Associativity using (TotalAssoc)
import Reduction.FatDiagonal as FD

-- Sections 1–3 of analysis/08-finite-defect-and-boundary.md,
-- followed by the actual instantiation of the checked §5 boundary assembly.
-- All translations and products below use the unchanged multiplication µ.

difference : {g l : K2} → Q g l → Q g l → Q g g
difference {g} a b = invEq (rightEquiv {g = g} a) b

opaque
  difference-equal : {g l : K2} (a b : Q g l)
                   → a ≡ b → difference a b ≡ one
  difference-equal {g} a b H =
    cong (invEq (rightEquiv {g = g} a)) (sym H ∙ sym (µ-lUnit a))
    ∙ retEq (rightEquiv {g = g} a) one

  difference-null→equal : {g l : K2} (a b : Q g l)
                        → difference a b ≡ one → a ≡ b
  difference-null→equal {g} a b zero =
    sym (µ-lUnit a)
    ∙ cong (λ t → µ t a) (sym zero)
    ∙ secEq (rightEquiv {g = g} a) b

defectFree : {g : K2} → FreeEnd g → Q g g
defectFree (l , h , x , k , y , z) =
  difference (µ (µ x y) z) (µ x (µ y z))

defectE : (g : K2) → E g × E g × E g → Q g g
defectE g v = defectFree (invEq (freeEndEquiv g) v)

Δ : (g : K2) → E g × E g × E g → Q g g
Δ = defectE

opaque
  defectE-at-chain : {g : K2} (γ : FreeEnd g)
                   → defectE g (fst (freeEndEquiv g) γ) ≡ defectFree γ
  defectE-at-chain {g} γ = cong defectFree (retEq (freeEndEquiv g) γ)

-- The ordinary target is only this pullback, not nullity of all of Δ.
pulledDefect : S³' → S³' → S³' → S³'
pulledDefect a b c = defectE (0ₖ 2) (ι a , ι b , ι c)

PulledDefectNull : Type
PulledDefectNull = (a b c : S³') → pulledDefect a b c ≡ one

opaque
  -- The cumulative coordinates of this chain are definitionally
  -- (ι x , ι (µ x y) , ι (µ (µ x y) z)). No null family is supplied.
  pulledDefect-null→TotalAssoc : PulledDefectNull → TotalAssoc
  pulledDefect-null→TotalAssoc null x y z =
    difference-null→equal (µ (µ x y) z) (µ x (µ y z))
      (sym (defectE-at-chain (0ₖ 2 , 0ₖ 2 , x , 0ₖ 2 , y , z))
       ∙ null x (µ x y) (µ (µ x y) z))

-- Unit associators, with exactly the path composites of §3.
opaque
  AL : {g k l : K2} (y : Q g k) (z : Q k l)
     → µ (µ one y) z ≡ µ one (µ y z)
  AL y z = cong (λ w → µ w z) (µ-lUnit y) ∙ sym (µ-lUnit (µ y z))

  AM : {g h l : K2} (x : Q g h) (z : Q h l)
     → µ (µ x one) z ≡ µ x (µ one z)
  AM x z = cong (λ w → µ w z) (µ-rUnit x)
         ∙ cong (µ x) (sym (µ-lUnit z))

  AR : {g h k : K2} (x : Q g h) (y : Q h k)
     → µ (µ x y) one ≡ µ x (µ y one)
  AR x y = µ-rUnit (µ x y) ∙ cong (µ x) (sym (µ-rUnit y))

o : (g : K2) → E g
o g = g , one

-- H₀: the first arrow is a unit.
γ₀ : {g : K2} → E g → E g → FreeEnd g
γ₀ {g} (k , u) (l , v) = l , g , one , k , u , invEq (leftEquiv u) v

opaque
  coordinates₀ : {g : K2} (q r : E g)
                → fst (freeEndEquiv g) (γ₀ q r) ≡ (o g , q , r)
  coordinates₀ {g} (k , u) (l , v) i =
    o g , (k , µ-lUnit u i) , (l , last i)
    where
    z : Q k l
    z = invEq (leftEquiv u) v

    last : µ (µ one u) z ≡ v
    last = cong (λ w → µ w z) (µ-lUnit u) ∙ secEq (leftEquiv u) v

  H₀ : {g : K2} (q r : E g) → defectE g (o g , q , r) ≡ one
  H₀ {g} q@(k , u) r@(l , v) =
    cong (defectE g) (sym (coordinates₀ q r))
    ∙ defectE-at-chain (γ₀ q r)
    ∙ difference-equal _ _ (AL u (invEq (leftEquiv u) v))

-- H₁: the middle arrow is a unit.
γ₁ : {g : K2} → E g → E g → FreeEnd g
γ₁ (h , x) (l , v) = l , h , x , h , one , invEq (leftEquiv x) v

opaque
  coordinates₁ : {g : K2} (p r : E g)
                → fst (freeEndEquiv g) (γ₁ p r) ≡ (p , p , r)
  coordinates₁ (h , x) (l , v) i =
    (h , x) , (h , µ-rUnit x i) , (l , last i)
    where
    z : Q h l
    z = invEq (leftEquiv x) v

    last : µ (µ x one) z ≡ v
    last = cong (λ w → µ w z) (µ-rUnit x) ∙ secEq (leftEquiv x) v

  H₁ : {g : K2} (p r : E g) → defectE g (p , p , r) ≡ one
  H₁ {g} p@(h , x) r@(l , v) =
    cong (defectE g) (sym (coordinates₁ p r))
    ∙ defectE-at-chain (γ₁ p r)
    ∙ difference-equal _ _ (AM x (invEq (leftEquiv x) v))

-- H₂: the last arrow is a unit.
γ₂ : {g : K2} → E g → E g → FreeEnd g
γ₂ (h , x) (k , u) = k , h , x , k , invEq (leftEquiv x) u , one

opaque
  coordinates₂ : {g : K2} (p q : E g)
                → fst (freeEndEquiv g) (γ₂ p q) ≡ (p , q , q)
  coordinates₂ (h , x) (k , u) i =
    (h , x) , (k , secEq (leftEquiv x) u i) , (k , last i)
    where
    y : Q h k
    y = invEq (leftEquiv x) u

    last : µ (µ x y) one ≡ u
    last = µ-rUnit (µ x y) ∙ secEq (leftEquiv x) u

  H₂ : {g : K2} (p q : E g) → defectE g (p , q , q) ≡ one
  H₂ {g} p@(h , x) q@(k , u) =
    cong (defectE g) (sym (coordinates₂ p q))
    ∙ defectE-at-chain (γ₂ p q)
    ∙ difference-equal _ _ (AR x (invEq (leftEquiv x) u))

-- §5: every input to the generic boundary assembly is now a closed term.
module ActualResidual (g : K2) where
  Space : Type
  Space = FD.Cof (FD.dmap (E g) (o g))

  boundary : (t : FD.D (E g) (o g))
           → defectE g (FD.dmap (E g) (o g) t) ≡ one
  boundary = FD.boundaryNull (E g) (o g) (one {g = g}) (defectE g)
    (H₀ {g}) (H₁ {g}) (H₂ {g})

  map : Space → Q g g
  map = FD.residual (E g) (o g) (one {g = g}) (defectE g)
    (H₀ {g}) (H₁ {g}) (H₂ {g})

  inclusion : E g × E g × E g → Space
  inclusion = cfcod (FD.dmap (E g) (o g))

  codomain-agrees : (v : E g × E g × E g)
                  → map (inclusion v) ≡ defectE g v
  codomain-agrees v = refl

  -- A target type only: no inhabitant or sphere identification is asserted.
  ResidualNull : Type
  ResidualNull = (t : Space) → map t ≡ one

restrictedResidual : S³' → S³' → S³' → S³'
restrictedResidual a b c = ActualResidual.map (0ₖ 2)
  (ActualResidual.inclusion (0ₖ 2) (ι a , ι b , ι c))

restrictedResidual-agrees : (a b c : S³')
                          → restrictedResidual a b c ≡ pulledDefect a b c
restrictedResidual-agrees a b c = refl

opaque
  residual-null→TotalAssoc : ActualResidual.ResidualNull (0ₖ 2) → TotalAssoc
  residual-null→TotalAssoc null = pulledDefect-null→TotalAssoc λ a b c →
    sym (restrictedResidual-agrees a b c)
    ∙ null (ActualResidual.inclusion (0ₖ 2) (ι a , ι b , ι c))
