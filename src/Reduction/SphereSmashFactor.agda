{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Reduction.SphereSmashFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong₂Funct)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.HITs.S2.Base using (S²; base; surf)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀_; _⋀∙_; ⋀→Homogeneous≡)
open import Reduction.FatDiagonal using (split-pushout-null)

-- §§1–3 of analysis/09-triple-hopf-factorization.md.
-- No target truncation or associativity assumption is used.

-- §1. The cubical two-sphere surface and its nullhomotopies.
surface : {Y : Type₀} (f : S² → Y)
  → Path (f base ≡ f base) refl refl
surface f = cong (cong f) surf

null-to-surface : {Y : Type₀} {y0 : Y} (f : S² → Y)
  → ((x : S²) → f x ≡ y0) → surface f ≡ refl
null-to-surface f h =
  subst (λ g → surface g ≡ refl) (sym (funExt h)) refl

surface-to-null : {Y : Type₀} (f : S² → Y)
  → surface f ≡ refl → (x : S²) → f x ≡ f base
surface-to-null f k base = refl
surface-to-null f k (surf i j) t = k t i j

-- The ordinary binary congruence identity, applied in the loop space.
diagonal-surface : {Y : Type₀} (F : S² → S² → Y)
  → surface (λ x → F x x)
    ≡ surface (λ x → F x base) ∙ surface (λ x → F base x)
diagonal-surface {Y = Y} F = cong₂Funct FΩ surf surf
  where
  FΩ : (base ≡ base) → (base ≡ base) → F base base ≡ F base base
  FΩ p q i = F (p i) (q i)

diagonal-right-null→left-null : {Y : Type₀} (y0 : Y)
  (F : S² → S² → Y)
  (hR : (x : S²) → F base x ≡ y0)
  (hD : (x : S²) → F x x ≡ y0)
  → (x : S²) → F x base ≡ y0
diagonal-right-null→left-null y0 F hR hD x =
  surface-to-null (λ x → F x base) leftSurfaceNull x ∙ hR base
  where
  leftSurfaceNull : surface (λ x → F x base) ≡ refl
  leftSurfaceNull =
    rUnit (surface (λ x → F x base))
    ∙ cong (surface (λ x → F x base) ∙_)
        (sym (null-to-surface (λ x → F base x) hR))
    ∙ sym (diagonal-surface F)
    ∙ null-to-surface (λ x → F x x) hD

-- Apply the calculation twice, uniformly in the remaining parameter.
module DiagonalThreeNull {Y : Type₀} (y0 : Y)
  (F : S² → S² → S² → Y)
  (Hfirst : (q r : S²) → F base q r ≡ y0)
  (Hdiag12 : (p r : S²) → F p p r ≡ y0)
  (Hdiag23 : (p q : S²) → F p q q ≡ y0)
  where

  coordinate-first-null : (q r : S²) → F base q r ≡ y0
  coordinate-first-null = Hfirst

  coordinate-second-null : (p r : S²) → F p base r ≡ y0
  coordinate-second-null p r =
    diagonal-right-null→left-null y0 (λ p q → F p q r)
      (λ q → Hfirst q r) (λ p → Hdiag12 p r) p

  coordinate-third-null : (p q : S²) → F p q base ≡ y0
  coordinate-third-null p q =
    diagonal-right-null→left-null y0 (F p)
      (coordinate-second-null p) (Hdiag23 p) q

  diagonal-three-null→coordinate-three-null :
    ((q r : S²) → F base q r ≡ y0)
    × ((p r : S²) → F p base r ≡ y0)
    × ((p q : S²) → F p q base ≡ y0)
  diagonal-three-null→coordinate-three-null =
    coordinate-first-null , coordinate-second-null , coordinate-third-null

open DiagonalThreeNull public

-- §2. Stock smash descent. The wedge nullhomotopy adjusts one input
-- witness; no prescribed compatibility or retention of both is required.
module BinaryDescent (A B : Pointed ℓ-zero) {Y : Type₀} (y0 : Y)
  (f : typ A → typ B → Y)
  (Hfirst : (b : typ B) → f (pt A) b ≡ y0)
  (Hsecond : (a : typ A) → f a (pt B) ≡ y0)
  where

  wedgeMap : A ⋁ B → Y
  wedgeMap w = f (fst (⋁↪ {A = A} {B = B} w))
                 (snd (⋁↪ {A = A} {B = B} w))

  wedgeNull : (w : A ⋁ B) → wedgeMap w ≡ y0
  wedgeNull =
    split-pushout-null {C = Unit}
      (λ _ → pt A) (λ _ → pt B) (λ _ → tt) (λ _ → refl)
      wedgeMap y0 Hsecond Hfirst

  binaryDescend : A ⋀ B → Y
  binaryDescend (inl tt) = y0
  binaryDescend (inr (a , b)) = f a b
  binaryDescend (push w i) = sym (wedgeNull w) i

  binaryDescend-base : binaryDescend (inl tt) ≡ y0
  binaryDescend-base = refl

  binaryDescend-tuple : (a : typ A) (b : typ B)
    → binaryDescend (inr (a , b)) ≡ f a b
  binaryDescend-tuple a b = refl

open BinaryDescent public using
  (binaryDescend; binaryDescend-base; binaryDescend-tuple)

-- §3. Descend twice, using homogeneous-target tuple detection between
-- the two descents. No compatibility of the three old witnesses is fixed.
module TripleDescent (A B C : Pointed ℓ-zero) {Y : Type₀} (y0 : Y)
  (homY : isHomogeneous (Y , y0))
  (F : typ A → typ B → typ C → Y)
  (Hfirst : (b : typ B) (c : typ C) → F (pt A) b c ≡ y0)
  (Hsecond : (a : typ A) (c : typ C) → F a (pt B) c ≡ y0)
  (Hthird : (a : typ A) (b : typ B) → F a b (pt C) ≡ y0)
  where

  firstDescend : typ C → A ⋀ B → Y
  firstDescend c = binaryDescend A B y0 (λ a b → F a b c)
    (λ b → Hfirst b c) (λ a → Hsecond a c)

  firstSmashNull : (s : A ⋀ B) → firstDescend (pt C) s ≡ y0
  firstSmashNull = funExt⁻
    (⋀→Homogeneous≡ {A = A} {B = B}
      {f = firstDescend (pt C)} {g = λ _ → y0} homY Hthird)

  tripleDescend : ((A ⋀∙ B) ⋀ C) → Y
  tripleDescend = binaryDescend (A ⋀∙ B) C y0
    (λ s c → firstDescend c s) (λ c → refl) firstSmashNull

  tripleDescend-base : tripleDescend (inl tt) ≡ y0
  tripleDescend-base = refl

  tripleDescend-tuple : (a : typ A) (b : typ B) (c : typ C)
    → tripleDescend (inr (inr (a , b) , c)) ≡ F a b c
  tripleDescend-tuple a b c = refl

open TripleDescent public using
  (tripleDescend; tripleDescend-base; tripleDescend-tuple)
