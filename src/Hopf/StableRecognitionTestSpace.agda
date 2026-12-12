{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionTestSpace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_; Σ)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit)
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Fin using (Iso-Bool-Fin2; fone)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using
  (H⁰[Unit,G]≅G; isContr-Hⁿ⁺¹[Unit,G])
open import LW.CohBase using (H)
open import LW.CohKunneth using (KunnethDegree)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)

-- The testing class is the product of the degree-one generators on a
-- specified finite product of RP∞. It has a chosen map representative.
Space : ℕ → Type
Space zero = Unit
Space (suc m) = EM ℤ/2 1 × Space m

product : (m : ℕ) → Space m → EM ℤ/2 m
product zero _ = fone
product (suc zero) (x , _) = x
product (suc (suc m)) (x , xs) = ⌣ₖ₂ {n = 1} {m = suc m} x (product (suc m) xs)

Scalar : ℕ → Type
Scalar zero = Bool
Scalar (suc _) = Unit

scalarIso : (n : ℕ) → Iso (H n Unit) (Scalar n)
scalarIso zero = compIso (equivToIso (H⁰[Unit,G]≅G {G = ℤ/2} .fst)) (invIso Iso-Bool-Fin2)
scalarIso (suc n) = isContr→Iso (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n) isContrUnit

-- Each successive coordinate is bounded by the remaining degree.
-- At the final leaf the only coefficient data is a Boolean in degree zero.
Coefficients : ℕ → ℕ → Type
Coefficients zero n = Scalar n
Coefficients (suc m) n = (d : ℕ) → d ≤ n → Coefficients m d

chart : (m n : ℕ) → Iso (H n (Space m)) (Coefficients m n)
chart zero n = scalarIso n
chart (suc m) n = compIso (KunnethDegree n (Space m))
  (codomainIsoDep (λ d → codomainIso (chart m d)))

coefficients-detect : (m n : ℕ) (a b : H n (Space m))
  → Iso.fun (chart m n) a ≡ Iso.fun (chart m n) b → a ≡ b
coefficients-detect m n = isoFunInjective (chart m n)

-- A profile follows a single coefficient through the finite Künneth
-- expansions and ends in degree zero. The RP exponent at a step is n-d.
Profile : ℕ → ℕ → Type
Profile zero zero = Unit
Profile zero (suc n) = Empty.⊥
Profile (suc m) n = Σ[ d ∈ ℕ ] ((d ≤ n) × Profile m d)

read-coefficient : (m n : ℕ) → Profile m n → Coefficients m n → Bool
read-coefficient zero zero _ c = c
read-coefficient zero (suc n) () c
read-coefficient (suc m) n (d , le , p) c = read-coefficient m d p (c d le)
