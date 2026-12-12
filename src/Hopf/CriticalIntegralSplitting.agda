{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; assoc)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ-assoc-Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnectedPath)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙)
open import Cubical.Homotopy.Group.LES using (ΩFibreIso)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ; isConnectedEM; EMFun-EM→ΩEM+1)
open import Hopf.CriticalLoopBoundary using (Fib)
open import Hopf.LocalSquares using (pointedSquare)
open import Hopf.FiberComparison using (lower-connectivity)
open import Hopf.FiberNullSplitting using (product-loop; product-iso; module Split)
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalIntegralLoop as Loop
import Hopf.PrimaryFiber as S
import Hopf.CriticalEvaluationCore as Core
open import Hopf.LoopingAction using (τ; τ-pointed)
import Hopf.LoopPrimitive as Primitive
import Hopf.CriticalIntegralSplittingFiberMiddle as Middle
import Hopf.CriticalIntegralSplittingFiberSecond as Second
import Hopf.CriticalIntegralSplittingFiberEncoding as Encoding

X = Loop.Space 3
Y = Fib (Loop.square∙ 3 3)
G = Ω X
Product = EM∙ ℤAbGroup 2 ×∙ (EM∙ ℤ/2 4 ×∙ EM∙ ℤ/2 5)

private
  field-loop = Iso-EM-ΩEM+1 {G = ℤ/2}
  integer-loop = Iso-EM-ΩEM+1 {G = ℤAbGroup}
  field-loop∙ : ∀ n → EM∙ ℤ/2 n ≃∙ Ω (EM∙ ℤ/2 (suc n))
  field-loop∙ n = isoToEquiv (field-loop n) , EM→ΩEM+1-0ₖ n

  opaque
    unfolding pointedSquare
    null-four : (x : Integral.Kℤ 3) → fst (Loop.square∙ 4 3) x ≡ 0ₖ {G = ℤ/2} 7
    null-four x = refl
    null-three : (x : Integral.Kℤ 2) → fst (Loop.square∙ 3 2) x ≡ 0ₖ {G = ℤ/2} 5
    null-three x = refl

-- First split Sq^4 at the space level. Only afterwards are loops taken.
-- This order makes the last coordinate a loop of a map defined on X.
first-stage : Iso (typ X) (typ Y × S.K 6)
first-stage = compIso (invIso Σ-assoc-Iso)
  (compIso (Split.split (typ Y) (S.K 7) (0ₖ 7)
    (λ z → fst (Loop.square∙ 4 3) (fst z)) (λ z → null-four (fst z)))
    (product-iso idIso (invIso (field-loop 6))))

first-stage-projection : (z : typ X) → fst (Iso.fun first-stage z) ≡ (fst z , snd z .fst)
first-stage-projection z = refl

-- The last coordinate keeps the specified fiber path.  This narrow
-- interface also records its translation law before taking loops.
first-stage-path : typ X → (0ₖ {G = ℤ/2} 7 ≡ 0ₖ 7)
first-stage-path z = sym (null-four (fst z)) ∙ snd z .snd

opaque
  first-stage-second : (z : typ X) → snd (Iso.fun first-stage z)
    ≡ Iso.inv (field-loop 6) (first-stage-path z)
  first-stage-second z = refl

  first-stage-action : (x : Integral.Kℤ 3)
    (p : fst (Loop.square∙ 3 3) x ≡ 0ₖ {G = ℤ/2} 6)
    (q : fst (Loop.square∙ 4 3) x ≡ 0ₖ {G = ℤ/2} 7)
    (h : 0ₖ {G = ℤ/2} 7 ≡ 0ₖ 7)
    → first-stage-path (x , p , q ∙ h) ≡ first-stage-path (x , p , q) ∙ h
  first-stage-action x p q h = assoc (sym (null-four x)) q h

FirstPoint : Type
FirstPoint = snd (Iso.fun first-stage (pt X)) ≡ 0ₖ {G = ℤ/2} 6

first-point : PT.∥ FirstPoint ∥₁
first-point = Iso.inv Tr.propTruncTrunc1Iso (fst (isConnectedPath 1
    (lower-connectivity (5 , refl) (isConnectedEM {G' = ℤ/2} 6))
      (snd (Iso.fun first-stage (pt X))) (0ₖ 6)))

first-stage-pointed : PT.∥ X ≃∙ (Y ×∙ EM∙ ℤ/2 6) ∥₁
first-stage-pointed = PT.map (λ p → isoToEquiv first-stage , ΣPathP (refl , p)) first-point

LoopNull : Type
LoopNull = (p : typ (Ω (EM∙ ℤAbGroup 3)))
  → fst (Ω→ (Loop.square∙ 3 3)) p ≡ refl

loop-null : PT.∥ LoopNull ∥₁
loop-null = PT.map build (Loop.At.square-loop-comparison 0 3)
  where
  build : ((x : Integral.Kℤ 2)
      → fst (Ω→ (Loop.square∙ 3 3)) (Iso.fun (integer-loop 2) x)
        ≡ Iso.fun (field-loop 5) (fst (Loop.square∙ 3 2) x)) → LoopNull
  build h p = cong (fst (Ω→ (Loop.square∙ 3 3))) (sym (Iso.sec (integer-loop 2) p))
    ∙ h (Iso.inv (integer-loop 2) p)
    ∙ cong (Iso.fun (field-loop 5)) (null-three (Iso.inv (integer-loop 2) p))
    ∙ EM→ΩEM+1-0ₖ 5

private
  double-loop : typ (Ω (Ω (EM∙ ℤ/2 6))) ≃ S.K 4
  double-loop = Encoding.double-equivalence 4

module SecondCoordinates (null : LoopNull) = Second.Coordinates
  (EM∙ ℤAbGroup 3) (EM∙ ℤ/2 6) (Integral.Kℤ 2) (S.K 4)
  (Loop.square∙ 3 3) null (invIso (integer-loop 2)) double-loop

second-stage : LoopNull → Iso (typ (Ω Y)) (Integral.Kℤ 2 × S.K 4)
second-stage null = SecondCoordinates.total null

second-stage-projection : (null : LoopNull) (p : typ (Ω Y))
  → fst (Iso.fun (second-stage null) p) ≡ Iso.inv (integer-loop 2) (cong fst p)
second-stage-projection null p = SecondCoordinates.first-value null p

-- The product description is an equivalence of underlying types. The
-- multiplication on its first two coordinates is deliberately retained
-- from Ω X, rather than replaced by the coordinatewise product law.
splitting : PT.∥ typ G ≃ typ Product ∥₁
splitting = PT.rec2 PT.squash₁ (λ e null → PT.∣ compEquiv (fst (Ω≃∙ e))
  (isoToEquiv (compIso (product-loop Y (EM∙ ℤ/2 6))
    (compIso (product-iso (second-stage null) (invIso (field-loop 5))) Σ-assoc-Iso))) ∣₁)
  first-stage-pointed loop-null

choices : PT.∥ FirstPoint × LoopNull ∥₁
choices = PT.rec2 PT.squash₁ (λ p h → PT.∣ p , h ∣₁) first-point loop-null

-- Record the concrete coordinates of the ordered splitting. In
-- particular its P coordinate covers τ of the specified reduction,
-- and its final coordinate is τ of a class already defined on X.
module Chosen (point : FirstPoint) (null : LoopNull) where
  first-equivalence : X ≃∙ (Y ×∙ EM∙ ℤ/2 6)
  first-equivalence = isoToEquiv first-stage , ΣPathP (refl , point)
  module Coordinates = Middle.Coordinates X Y (EM∙ ℤ/2 6)
    (Integral.Kℤ 2) (S.K 4) (S.K 5) first-equivalence
    (second-stage null) (invIso (field-loop 5))
  opaque
    equivalence : typ G ≃ typ Product
    equivalence = Coordinates.equivalence

  opaque
    unfolding equivalence
    forward : (g : typ G) → fst equivalence g ≡ fst Coordinates.equivalence g
    forward g = refl

  p-map : typ G → Integral.Kℤ 2
  p-map g = fst (fst equivalence g)
  a-map : typ G → S.K 4
  a-map g = fst (snd (fst equivalence g))
  b-map : typ G → S.K 5
  b-map g = snd (snd (fst equivalence g))

  x : S.H 2 (typ G)
  x = S.pull 2 p-map Core.y
  a : S.H 4 (typ G)
  a = ST.∣ a-map ∣₂
  b : S.H 5 (typ G)
  b = ST.∣ b-map ∣₂
  β : S.H 6 (typ X)
  β = ST.∣ (λ z → snd (Iso.fun first-stage z)) ∣₂

  opaque
    middle-value : (g : typ G) → a-map g ≡ snd (Iso.fun (second-stage null)
      (cong fst (fst (Ω→ (≃∙map first-equivalence)) g)))
    middle-value g = cong (λ z → fst (snd z)) (forward g) ∙ Coordinates.middle-value g

    middle-class : Path (S.H 4 (typ G))
      ST.∣ (λ g → fst (snd (fst equivalence g))) ∣₂ a
    middle-class = refl

    middle-model : a ≡ Coordinates.middle-class-value
    middle-model = cong ST.∣_∣₂ (funExt λ g → cong (λ z → fst (snd z)) (forward g))

    middle-pull : (W : Type) (r : W → typ G) (q : W → typ (Ω Y))
      → ((w : W) → cong fst (fst (Ω→ (≃∙map first-equivalence)) (r w)) ≡ q w)
      → S.pull 4 r a ≡ ST.∣ (λ w → snd (Iso.fun (second-stage null) (q w))) ∣₂
    middle-pull W r q path = cong (S.pull 4 r) middle-model ∙ Coordinates.middle-pull W r q path

  private
    first-base : Iso.fun first-stage (pt X) ≡ pt (Y ×∙ EM∙ ℤ/2 6)
    first-base = ΣPathP (refl , point)
    first-loop : typ G → typ (Ω (Y ×∙ EM∙ ℤ/2 6))
    first-loop = fst (Ω→ (Iso.fun first-stage , first-base))
    base-loop : (g : typ G) → cong fst (cong fst (first-loop g)) ≡ cong fst g
    base-loop g j i = fst (fst
      (doubleCompPath-filler (sym first-base) (cong (Iso.fun first-stage) g) first-base (~ j) i))
    opaque
      projection : (g : typ G) → p-map g ≡ Iso.inv (integer-loop 2) (cong fst g)
      projection g = cong fst (forward g) ∙ Coordinates.first-value g
        ∙ second-stage-projection null (cong fst (first-loop g))
        ∙ cong (Iso.inv (integer-loop 2)) (base-loop g)
    opaque
      reduction-decode : (γ : typ (Ω (EM∙ ℤAbGroup 3)))
        → Integral.reduction 2 (Iso.inv (integer-loop 2) γ)
          ≡ Iso.inv (field-loop 2) (cong (Integral.reduction 3) γ)
      reduction-decode γ = sym (Iso.ret (field-loop 2) (Integral.reduction 2 (Iso.inv (integer-loop 2) γ)))
        ∙ cong (Iso.inv (field-loop 2))
          (EMFun-EM→ΩEM+1 {ϕ = ℤ→Fin 1 , isHomℤ→Fin 1} 2 (Iso.inv (integer-loop 2) γ))
        ∙ cong (λ γ → Iso.inv (field-loop 2) (cong (Integral.reduction 3) γ)) (Iso.sec (integer-loop 2) γ)
    u-map : X →∙ EM∙ ℤ/2 3
    u-map = (λ z → Integral.reduction 3 (fst z)) , refl
    opaque
      bottom-value : (g : typ G) → Integral.reduction 2 (p-map g)
        ≡ Iso.inv (field-loop 2) (fst (Ω→ u-map) g)
      bottom-value g = cong (Integral.reduction 2) (projection g) ∙ reduction-decode (cong fst g)
        ∙ cong (Iso.inv (field-loop 2))
          (λ i → doubleCompPath-filler refl (cong (fst u-map) g) refl i)

  opaque
    bottom-coordinate : x ≡ τ X 2 (Loop.bottom 3)
    bottom-coordinate = cong ST.∣_∣₂ (funExt bottom-value) ∙ sym (τ-pointed X 2 u-map)

  private
    β-map : X →∙ EM∙ ℤ/2 6
    β-map = (λ z → snd (Iso.fun first-stage z)) , point
    opaque
      last-loop : (g : typ G) → cong snd (first-loop g) ≡ fst (Ω→ β-map) g
      last-loop g = cong-∙∙ snd (sym first-base) (cong (Iso.fun first-stage) g) first-base
    opaque
      last-value : (g : typ G) → b-map g ≡ Iso.inv (field-loop 5) (fst (Ω→ β-map) g)
      last-value g = cong (λ z → snd (snd z)) (forward g)
        ∙ Coordinates.last-value g
        ∙ cong (Iso.inv (field-loop 5)) (last-loop g)

  opaque
    last-coordinate : b ≡ τ X 5 β
    last-coordinate = cong ST.∣_∣₂ (funExt last-value) ∙ sym (τ-pointed X 5 β-map)

  opaque
    bottom-primitive : Primitive.At.Primitive X 2 x
    bottom-primitive = subst (Primitive.At.Primitive X 2) (sym bottom-coordinate)
      (Primitive.At.suspension-primitive X 2 (Loop.bottom 3))
    last-primitive : Primitive.At.Primitive X 5 b
    last-primitive = subst (Primitive.At.Primitive X 5) (sym last-coordinate)
      (Primitive.At.suspension-primitive X 5 β)
