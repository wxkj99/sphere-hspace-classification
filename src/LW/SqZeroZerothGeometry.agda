{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.SqZeroZerothGeometry where

-- Geometric input for the degree-one zeroth square.
-- The pointed smash mapping space is a set, so its swap paths are unique.
-- Zeroth and the abstract Gysin cup equivalence prove that the canonical
-- cup cell, and hence the diagonal commutativity family, is nontrivial.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module ⌣Eq)
import Cubical.HITs.S1 as Circle
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool ; true ; false)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.EilenbergMacLane1 using (emloop)
open import Cubical.HITs.SmashProduct
open import Cubical.HITs.Pushout using (inr ; inl ; push)
open import Cubical.HITs.Susp using (Susp∙ ; S¹IsoSuspBool)
open import Cubical.HITs.Sn using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected ; isConnectedRetractFromIso)
open import LW.Compat.Connected using (isConnected→∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (isHomogeneousEM ; ΩEM₁Iso ; emloop-id)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (⌣ₖ-0ₖ ; 0ₖ-⌣ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (⌣ₖ-commℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf
  using (RP→EM-ℤ/2-CharacIso)
open import LW.Compat using (RP∞' ; RP∞'→SetRecβ)
open import LW.Steenrod.Base using
  (Sq ; SqTot ; SqIneq ; SteenrodFunType ; isSetSteenrodFunType
  ; preSq ; preSqCoh ; preSqCohComm ; SteenrodFun ; SteenrodFunId)
open import LW.Steenrod.SumTemp2 using (projˣ ; ⌣ₖ₂)
open import LW.CohBase
open import LW.CohKunneth using (coefficient ; T-coefficient)
import LW.Steenrod.Zeroth as Z
open PlusBis

private
  variable ℓ : Level

opaque
  -- Evaluation of a triangle in a set. This avoids unfolding the
  -- construction of the set-recursion beta paths.
  set-triangle-eval : ∀ {ℓa ℓb} {X : Type ℓa} {Y : Type ℓb}
    (h : isSet X) (f : X → Y) {a b c : X}
    (p : a ≡ b) (q : b ≡ c) (r : a ≡ c)
    → cong f p ∙ cong f q ≡ cong f r
  set-triangle-eval h f {a = a} {c = c} p q r =
    sym (cong-∙ f p q) ∙ cong (cong f) (h a c (p ∙ q) r)

  loop-square-null : ∀ {ℓ} {Y : Type ℓ} {x y : Y}
    (r : x ≡ y) (p : x ≡ x) (q : y ≡ y)
    → Square r r p q → p ≡ refl → q ≡ refl
  loop-square-null r p q s z =
    transport (λ j → (λ i → s i j) ≡ refl) z

  homotopy-loop-null : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy}
    (f g : X → Y) → f ≡ g → {x : X} (p : x ≡ x)
    → cong g p ≡ refl → cong f p ≡ refl
  homotopy-loop-null f g h p = transport (λ k → cong (h (~ k)) p ≡ refl)

  -- The actual coherence supplied by the set recursion. Its middle path
  -- is the projection of preSqCohComm, not the raw cup-commutativity path.
  SteenrodFunId-coherence : (X : RP∞' ℓ-zero) (n : fst X → ℕ)
    (x : fst X) (g : (z : fst X) → EM ℤ/2 (n z))
    → SteenrodFunId X n x g
        ∙ (λ i → fst (preSqCohComm X x n i) g)
      ≡ SteenrodFunId X n (LW.Compat.RP∞'-fields.notRP∞' X x) g
  SteenrodFunId-coherence X n x g =
    set-triangle-eval (isSetSteenrodFunType X n) (λ t → fst t g)
      (β x) (preSqCohComm X x n) (β (LW.Compat.RP∞'-fields.notRP∞' X x))
    where
    β : (z : fst X) → SteenrodFun X n ≡ (preSq X z n , preSqCoh X z n)
    β = RP∞'→SetRecβ (isSetSteenrodFunType X n) X
      (λ z → preSq X z n , preSqCoh X z n)
      (λ z → preSqCohComm X z n)

-- The coefficient has internal degree 1, hence RP exponent 2 - 1 = 1.
u¹-coefficient : EM ℤ/2 1 → EM ℤ/2 1
u¹-coefficient y = projˣ (EM ℤ/2) 2 1 (SqIneq 1 0 (1 , refl))
  (Iso.fun (RP→EM-ℤ/2-CharacIso 2) (λ u → totalEM 1 u y))

u¹-coefficient-Sq : (y : EM ℤ/2 1)
  → u¹-coefficient y ≡ Sq 1 0 (1 , refl) y
u¹-coefficient-Sq y = refl

opaque
  u¹-coefficient-SqH : {W : Type ℓ} (y : H 1 W)
    → coefficient 2 1 (SqIneq 1 0 (1 , refl)) (T 1 y)
      ≡ SqH 1 0 (1 , refl) y
  u¹-coefficient-SqH = T-coefficient 1 0 (1 , refl)

  -- The final passage to cohomology needs only a pointwise EM identity.
  SqH-zero-deg1-from-EM : ((y : EM ℤ/2 1) → Sq 1 0 (1 , refl) y ≡ y)
    → {W : Type ℓ} (y : H 1 W) → SqH 1 0 (1 , refl) y ≡ y
  SqH-zero-deg1-from-EM p = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt (λ w → p (f w))))

-- The reduced suspension of the pointed two-element set, with the base
-- meridian killed by the constructor 𝕝∙.
A : Pointed ℓ-zero
A = Bool , true

γ : Z.Suspσ A → EM ℤ/2 1
γ Z.𝕟 = 0ₖ 1
γ (Z.𝕝 false i) = emloop (RingStr.1r (snd ℤ/2Ring)) i
γ (Z.𝕝 true i) = 0ₖ 1
γ (Z.𝕝∙ i j) = 0ₖ 1

γ∙ : Z.Suspσ∙ A →∙ EM∙ ℤ/2 1
γ∙ = γ , refl

γ-loop : cong γ (Z.𝕝 false) ≡ emloop (RingStr.1r (snd ℤ/2Ring))
γ-loop = refl

γ-base-loop : cong γ (Z.𝕝 true) ≡ refl
γ-base-loop = refl

-- Using the two-basepoint smash avoids making a new choice of the
-- coherence between the left and right cup-zero laws.
cupSmash : Smash (Z.Suspσ∙ A) (Z.Suspσ∙ A) → EM ℤ/2 2
cupSmash basel = 0ₖ 2
cupSmash baser = 0ₖ 2
cupSmash (proj a b) = ⌣ₖ₂ {n = 1} {m = 1} (γ a) (γ b)
cupSmash (gluel a i) = ⌣ₖ-0ₖ {G'' = ℤ/2Ring} 1 1 (γ a) i
cupSmash (gluer b i) = 0ₖ-⌣ₖ {G'' = ℤ/2Ring} 1 1 (γ b) i

F : Z.Suspσ∙ A ⋀∙ Z.Suspσ∙ A →∙ EM∙ ℤ/2 2
F = cupSmash ∘ ⋀→Smash , refl

F-product : (a b : Z.Suspσ A)
  → fst F (inr (a , b)) ≡ ⌣ₖ₂ {n = 1} {m = 1} (γ a) (γ b)
F-product a b = refl

opaque
  -- This is the unpointed commutativity path with its degree transport
  -- removed, NOT a computation rule for the path Fc below.
  cup-comm₁₁ : (x y : EM ℤ/2 1)
    → ⌣ₖ₂ {n = 1} {m = 1} x y ≡ ⌣ₖ₂ {n = 1} {m = 1} y x
  cup-comm₁₁ x y = ⌣ₖ-commℤ/2 1 1 x y
    ∙ (λ i → subst (EM ℤ/2) (isSetℕ 2 2 (+'-comm 1 1) refl i)
        (⌣ₖ₂ {n = 1} {m = 1} y x))
    ∙ transportRefl (⌣ₖ₂ {n = 1} {m = 1} y x)

  -- Homogeneous normalization supplies the FULL pointed smash path
  -- required by Zeroth, including the two axes and their intersection.
  Fc : F ≡ Z.makeComm F
  Fc = ⋀→∙Homogeneous≡ (isHomogeneousEM 2)
    (λ a b → cup-comm₁₁ (γ a) (γ b))

opaque
  Suspσ-connected : isConnected 2 (Z.Suspσ A)
  Suspσ-connected = isConnectedRetractFromIso 2
    (compIso (Z.Iso-Suspσ-Susp A) (invIso S¹IsoSuspBool)) (sphereConnected 1)

  isSetSmashMaps : isSet (Z.Suspσ∙ A ⋀∙ Z.Suspσ∙ A →∙ EM∙ ℤ/2 2)
  isSetSmashMaps = isOfHLevelRetractFromIso 2 SmashAdjIso
    (isConnected→∙ 2 1 Suspσ-connected
      (isConnected→∙ 2 2 Suspσ-connected (hLevelEM ℤ/2 2)))

  Fc-unique : (p : F ≡ Z.makeComm F) → p ≡ Fc
  Fc-unique p = isSetSmashMaps F (Z.makeComm F) p Fc

  Fc-diagonal-unique : (p : F ≡ Z.makeComm F)
    → Z.P1 A (EM∙ ℤ/2 2) F p ≡ Z.P1 A (EM∙ ℤ/2 2) F Fc
  Fc-diagonal-unique p = cong (Z.P1 A (EM∙ ℤ/2 2) F) (Fc-unique p)

module CupZeroth = Z.theorem A (EM∙ ℤ/2 2) F Fc

opaque
  cup-diagonal-canonical : CupZeroth.Fun1 ≡ CupZeroth.Fun2
  cup-diagonal-canonical = CupZeroth.main

-- The canonical cell is compared directly with the cup-with-circle map.
-- The filler already constructed in Zeroth supplies all four edge
-- normalizations; no formula for raw cup commutativity is used.
CircleMaps : Type
CircleMaps = (Circle.S¹ , Circle.base) →∙ EM∙ ℤ/2 2

private
  circleMap : (b : EM ℤ/2 2) → b ≡ b → b ≡ 0ₖ 2 → CircleMaps
  fst (circleMap b p q) Circle.base = b
  fst (circleMap b p q) (Circle.loop j) = p j
  snd (circleMap b p q) = q

cupCircle : Z.Suspσ A → CircleMaps
cupCircle a = circleMap (fst F (inr (a , Z.𝕟)))
  (λ j → fst F (inr (a , Z.𝕝 false j)))
  (λ t → fst F (push (inl a) (~ t)))

canonical-image : Path (Path (EM ℤ/2 2) (0ₖ 2) (0ₖ 2)) refl refl
canonical-image i j = fst F (Z.canon A (EM∙ ℤ/2 2) F Fc false i j)

private
  normalizedCircle : (k i : I) → CircleMaps
  normalizedCircle k i =
    circleMap (fst F (push (inl (Z.𝕝 false i)) (~ k)))
      (λ j → fst F (Z.P2𝕝f* A false i j k))
      (λ t → fst F (push (inl (Z.𝕝 false i)) (~ k ∧ ~ t)))

  normalizedCircleLoop : (k : I)
    → normalizedCircle k i0 ≡ normalizedCircle k i0
  normalizedCircleLoop k i = normalizedCircle k i

  circleFromLoop : (0ₖ {G = ℤ/2} 2 ≡ 0ₖ 2) → CircleMaps
  circleFromLoop p = circleMap (0ₖ 2) p refl

opaque
  canonical-null→cupCircle-loop-null : canonical-image ≡ refl
    → cong cupCircle (Z.𝕝 false) ≡ refl
  canonical-null→cupCircle-loop-null z =
    transport (λ k → normalizedCircleLoop (~ k) ≡ refl)
      (cong (λ s i → circleFromLoop (s i)) z)

  cupCircle-Gysin : cupCircle ≡ (⌣Eq.pre-g ℤ/2CommRing 1 1 ∘ γ)
  cupCircle-Gysin = funExt λ a → →∙Homogeneous≡ (isHomogeneousEM 2)
    (funExt λ { Circle.base → refl ; (Circle.loop j) → refl })

  emloop-one-nonzero :
    emloop {Group = AbGroup→Group ℤ/2} (RingStr.1r (snd ℤ/2Ring)) ≡ refl → ⊥
  emloop-one-nonzero z = snotz (cong fst
    (isoInvInjective (ΩEM₁Iso (AbGroup→Group ℤ/2))
      (RingStr.1r (snd ℤ/2Ring)) (0ₖ {G = ℤ/2} 0)
      (z ∙ sym (emloop-id (AbGroup→Group ℤ/2)))))

  canonical-image-nonzero : canonical-image ≡ refl → ⊥
  canonical-image-nonzero z = emloop-one-nonzero
    (isoFunInjective
      (congIso (equivToIso (⌣Eq.pre-g ℤ/2CommRing 1 1
        , ⌣Eq.g-equiv ℤ/2CommRing 1 1)))
      (emloop (RingStr.1r (snd ℤ/2Ring))) refl
      (transport (λ k → cong (cupCircle-Gysin k) (Z.𝕝 false) ≡ refl)
        (canonical-null→cupCircle-loop-null z)))

  P1-family-nontrivial :
    ((a : Z.Suspσ A) → Z.P1 A (EM∙ ℤ/2 2) F Fc a ≡ refl) → ⊥
  P1-family-nontrivial z = canonical-image-nonzero
    (homotopy-loop-null (Z.P2 A (EM∙ ℤ/2 2) F Fc) (λ _ → refl)
      (funExt p2null) (Z.𝕝 false) refl)
    where
    p2null : (a : Z.Suspσ A) → Z.P2 A (EM∙ ℤ/2 2) F Fc a ≡ refl
    p2null a = loop-square-null (cong (fst F) (Z.Δσ A a))
      (Z.P1 A (EM∙ ℤ/2 2) F Fc a) (Z.P2 A (EM∙ ℤ/2 2) F Fc a)
      (Z.mainlemma A (EM∙ ℤ/2 2) F Fc a) (z a)
