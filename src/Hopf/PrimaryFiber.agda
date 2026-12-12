module Hopf.PrimaryFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; equiv-proof)
open import Cubical.Foundations.Pointed using (Pointed; _→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; predℕ; doubleℕ)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM; EM→ΩEM+1; ΩEM+1→EM)
import Cubical.Cohomology.EilenbergMacLane.Base as EMH
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Hopf.Algebra using (pow2; Op; Cycle; z)
import Hopf.LocalSquares as Local
open import Hopf.Dimensions using (pow2-positive; pow2-mono)
open import Hopf.DegreeLemmas using (loop-factor-degree; double-as-sum; critical-degree)

K : ℕ → Type
K = EM ℤ/2

H : ℕ → Type → Type
H n = EMH.coHom n ℤ/2

ι : (m : ℕ) → H m (K m)
ι m = ST.∣ (λ x → x) ∣₂

pull : {X Y : Type} (n : ℕ) → (X → Y) → H n Y → H n X
pull n f = ST.map (λ a x → a (f x))

-- Actual pointed squares, rather than a choice of representatives for
-- all quotient operations. Products below act rightmost first.
s : (r m : ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 (m + r)
s = Local.pointedSquare

import Hopf.RawCompatibility as RC
import Cubical.HITs.SetQuotients as Q

import Hopf.GeometricAdem as GA
import Hopf.GeometricAdemMaster as GM

-- The actual total square and its swapped iterate have identical
-- Künneth rows. Residue extraction gives the relations for descent.
geometricAdem : RC.GeometricAdem
geometricAdem = GA.from-master GM.master

act : {X : Type} (m r : ℕ) → Op r → H m X → H (m + r) X
act m r a x = Q.rec ST.squash₂ (λ b → RC.eval m b x)
                (RC.respects-from-Adem geometricAdem m r x) a

rho : (m r : ℕ) → Op r → H (m + r) (K m)
rho m r a = act m r a (ι m)

import Hopf.StableRecognition as SR
open import Hopf.ShortStableRecognition using (cartan-serre)

-- In the stable range the only polynomial monomials are single generators.
-- Identify their evaluation directly, rather than propagating edge cases.
opaque
  A : (m r : ℕ) → 1 ≤ m → r < m → isEquiv (rho m r)
  A m r positive stable = SR.Recognition.stable-recognition geometricAdem m r positive stable cartan-serre

A′ : (m r : ℕ) → 1 ≤ m → r < m → (θ : H (m + r) (K m))
   → PT.∥ Σ[ a ∈ Op r ] (rho m r a ≡ θ) ∥₁
A′ m r pos st θ = PT.∣ equiv-proof (A m r pos st) θ .fst ∣₁

B : ℕ → ℕ → Type
B j m = (l : ℕ) → l ≤ j → K (m + pow2 l)

b₀ : (j m : ℕ) → B j m
b₀ j m l _ = 0ₖ {G = ℤ/2} (m + pow2 l)

primary : (j m : ℕ) → K m → B j m
primary j m x l _ = s (pow2 l) m .fst x

F : ℕ → ℕ → Type
F j m = Σ[ x ∈ K m ] (primary j m x ≡ b₀ j m)

primary₀ : (j m : ℕ) → primary j m (0ₖ {G = ℤ/2} m) ≡ b₀ j m
primary₀ j m i l _ = s (pow2 l) m .snd i

f₀ : (j m : ℕ) → F j m
f₀ j m = 0ₖ {G = ℤ/2} m , primary₀ j m

p : (j m : ℕ) → F j m → K m
p j m = fst

u : (j m : ℕ) → H m (F j m)
u j m = pull m (p j m) (ι m)

forget : (j k m : ℕ) → j ≤ k → F k m → F j m
forget j k m jk (x , h) = x , (λ i l lj → h i l (≤-trans lj jk))

ΩB : ℕ → ℕ → Type
ΩB j m = b₀ j m ≡ b₀ j m

ell : (j m : ℕ) → ΩB j m → F j m
ell j m γ = 0ₖ {G = ℤ/2} m , primary₀ j m ∙ γ

restrict : (j m n : ℕ) → H n (F j m) → H n (ΩB j m)
restrict j m n = pull n (ell j m)

