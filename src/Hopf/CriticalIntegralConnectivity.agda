{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; fiberProjIso)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Hopf.FiberComparison as Comparison
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalBaseIntegral as Integral
import Hopf.TripleJoinBase as Triple

private
  Coordinate : (n r : ℕ) → Integral.Kℤ n → Type
  Coordinate n r x = fst (Loop.square∙ r n) x ≡ 0ₖ {G = ℤ/2} (n + r)

  coordinate-connected : (n r : ℕ) → 1 ≤ r → (x : Integral.Kℤ n)
    → isConnected (suc n) (Coordinate n r x)
  coordinate-connected n r positive x = isConnectedPath (suc n)
    (Comparison.lower-connectivity
      (suc-≤-suc (subst (_≤ n + r) (+-suc n 0 ∙ cong suc (+-zero n))
        (≤-+-≤ ≤-refl positive))) (isConnectedEM {G' = ℤ/2} (n + r))) _ _

  fiber-connected : (n : ℕ) (x : Integral.Kℤ n)
    → isConnected (suc n) (Coordinate n 3 x × Coordinate n 4 x)
  fiber-connected n x = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso (suc n))
    (isOfHLevel× 0 (coordinate-connected n 3 (2 , refl) x)
      (coordinate-connected n 4 (3 , refl) x))

opaque
  connected : (n : ℕ) → isConnected (suc n) (typ (Loop.Space n))
  connected n = isConnectedFun→isConnected (suc n)
    (isConnectedComp (λ _ → tt) fst (suc n)
      (isConnected→isConnectedFun (suc n) (isConnectedEM {G' = ℤAbGroup} n))
      (λ x → isConnectedRetractFromIso (suc n)
        (invIso (fiberProjIso (Integral.Kℤ n) (λ x → Coordinate n 3 x × Coordinate n 4 x) x))
        (fiber-connected n x)))

module Base = Triple.Finite (typ (Loop.Space 3)) (pt (Loop.Space 3))
module BaseComparison = Base.Connected (connected 3)
