{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Obstruction.TripleHopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; compEquiv; invEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed using (Pointed; _→∙_)
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Structures.Pointed using (pointed-sip)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.HITs.S2.Base using (S²; S²∙; base)
open import Cubical.HITs.Susp.Base using (S²≃SuspS¹)
open import Cubical.HITs.Pushout.Base using (inl; inr)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀_; _⋀∙_; _⋀→∙_; ⋀^→Homogeneous≡)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)

open import Quaternion.Instance using (S³'; one; µ-rUnit)
open import Geometry.QuaternionCoordinates
  using (leftEquiv; ι; E; fixedFiberTriangleEquiv)
open import Geometry.TotalPathJoin using (E₀≃S²)
open import Obstruction.FiniteDefect
  using (defectE; H₀; H₁; H₂; pulledDefect; pulledDefect-null→TotalAssoc; o;
         defectE-at-chain; difference-equal)
open import Reduction.Associativity using (TotalAssoc)
open import Reduction.SphereSmashFactor
  using (module DiagonalThreeNull; tripleDescend)

-- §§4–5 of analysis/09-triple-hopf-factorization.md.
-- Homogeneity uses only left translations and the right unit law.
X : Pointed ℓ-zero
X = S³' , one

homX : isHomogeneous X
homX x = pointed-sip X (S³' , x) (leftEquiv x , µ-rUnit x)

V : S² ≃ E (0ₖ 2)
V = compEquiv S²≃SuspS¹ (invEquiv E₀≃S²)

-- Both forward basepoint images in Susp S¹ are definitionally north.
Vpt : fst V base ≡ o (0ₖ 2)
Vpt = retEq E₀≃S² (o (0ₖ 2))

F : S² → S² → S² → S³'
F a b c = defectE (0ₖ 2) (fst V a , fst V b , fst V c)

firstface : (b c : S²) → F base b c ≡ one
firstface b c =
  cong (λ t → defectE (0ₖ 2) (t , fst V b , fst V c)) Vpt
  ∙ H₀ (fst V b) (fst V c)

diag12 : (a c : S²) → F a a c ≡ one
diag12 a c = H₁ (fst V a) (fst V c)

diag23 : (a b : S²) → F a b b ≡ one
diag23 a b = H₂ (fst V a) (fst V b)

module FaceNull = DiagonalThreeNull one F firstface diag12 diag23

-- A closed map, not an assertion of nullity.
alpha : ((S²∙ ⋀∙ S²∙) ⋀ S²∙) → S³'
alpha = tripleDescend S²∙ S²∙ S²∙ one homX F
  FaceNull.coordinate-first-null
  FaceNull.coordinate-second-null
  FaceNull.coordinate-third-null

alpha-base : alpha (inl tt) ≡ one
alpha-base = refl

alpha-tuple : (a b c : S²)
  → alpha (inr (inr (a , b) , c)) ≡ F a b c
alpha-tuple a b c = refl

alpha∙ : ((S²∙ ⋀∙ S²∙) ⋀∙ S²∙) →∙ X
alpha∙ = alpha , refl

-- The chosen fiber inclusion; no identification with an external η convention.
h : S³' → S²
h x = invEq V (ι x)

hpoint : h one ≡ base
hpoint = cong (invEq V) (sym Vpt) ∙ retEq V base

h∙ : X →∙ S²∙
h∙ = h , hpoint

H³ : ((X ⋀∙ X) ⋀ X) → ((S²∙ ⋀∙ S²∙) ⋀ S²∙)
H³ = fst ((h∙ ⋀→∙ h∙) ⋀→∙ h∙)

factor : ((X ⋀∙ X) ⋀ X) → S³'
factor = alpha ∘ H³

factor-tuple : (x y z : S³')
  → factor (inr (inr (x , y) , z)) ≡ pulledDefect x y z
factor-tuple x y z i = defectE (0ₖ 2)
  (secEq V (ι x) i , secEq V (ι y) i , secEq V (ι z) i)

-- Only the type of the remaining nullhomotopy is exported, not an inhabitant.
FactorNull : Type
FactorNull = (s : (X ⋀∙ X) ⋀ X) → factor s ≡ one

factor-null→TotalAssoc : FactorNull → TotalAssoc
factor-null→TotalAssoc null = pulledDefect-null→TotalAssoc λ x y z →
  sym (factor-tuple x y z) ∙ null (inr (inr (x , y) , z))

-- §7: tuple values determine the closed map, independently of witnesses.
alpha-unique : (beta : ((S²∙ ⋀∙ S²∙) ⋀ S²∙) → S³')
  → ((a b c : S²) → beta (inr (inr (a , b) , c)) ≡ F a b c)
  → alpha ≡ beta
alpha-unique beta tuples =
  ⋀^→Homogeneous≡ 2 (λ _ → S²∙) {f = alpha} {g = beta} homX
    λ { ((a , b) , c) → sym (tuples a b c) }

-- The converse implication, without a claim about round trips of witnesses.
TotalAssoc→FactorNull : TotalAssoc → FactorNull
TotalAssoc→FactorNull A = funExt⁻
  (⋀^→Homogeneous≡ 2 (λ _ → X) {f = factor} {g = λ _ → one} homX
    λ { ((x , y) , z) → factor-tuple x y z ∙ pulledNull (x , y , z) })
  where
  pulled : S³' × S³' × S³' → S³'
  pulled (x , y , z) = pulledDefect x y z

  ordinaryNull : (t : S³' × S³' × S³')
    → pulled (fst fixedFiberTriangleEquiv t) ≡ one
  ordinaryNull (x , y , z) =
    defectE-at-chain (0ₖ 2 , 0ₖ 2 , x , 0ₖ 2 , y , z)
    ∙ difference-equal _ _ (A x y z)

  pulledNull : (t : S³' × S³' × S³') → pulled t ≡ one
  pulledNull t =
    cong pulled (sym (secEq fixedFiberTriangleEquiv t))
    ∙ ordinaryNull (invEq fixedFiberTriangleEquiv t)
