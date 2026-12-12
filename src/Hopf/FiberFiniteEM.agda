{-# OPTIONS --lossy-unification #-}
module Hopf.FiberFiniteEM where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.FinSet.Base using (isFinSet; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isContr→isFinSet; EquivPresIsFinSet)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ; EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.PrimaryFiber as S
import Hopf.Algebra as A
open import Hopf.ActionLaws using (zeroH)

opaque
  connected-zero : (r d : ℕ) (X : Pointed₀) → isConnected (suc d) (X .fst)
    → suc r < d → (x : S.H (suc r) (X .fst)) → x ≡ zeroH (suc r)
  connected-zero r d X connected bound = E.coHomPointedElim r (X .snd)
    (λ _ → ST.squash₂ _ _) λ f based → cong ST.∣_∣₂ (funExt (null f based))
    where
    n : ℕ
    n = suc r
    point : Unit → X .fst
    point _ = X .snd
    point-connected : isConnectedFun (suc n) point
    point-connected = isConnectedFun≤ (suc n) d point bound
      (isConnectedPoint d connected (X .snd))
    null : (f : X .fst → EM ℤ/2 n) → f (X .snd) ≡ 0ₖ {G = ℤ/2} n
      → (x : X .fst) → f x ≡ 0ₖ {G = ℤ/2} n
    null f based = Iso.inv (elim.isIsoPrecompose point (suc n)
      (λ x → (f x ≡ 0ₖ {G = ℤ/2} n) ,
        isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _) point-connected) (λ _ → based)

opaque
  finite : (d n : ℕ) → 1 ≤ d → 1 ≤ n → suc n ≤ d + d
    → isFinSet (S.H n (S.K d))
  finite d zero dp bad bound = Empty.rec (¬-<-zero bad)
  finite d (suc r) dp positive bound = choose (splitℕ-≤ d (suc r))
    where
    choose : (d ≤ suc r) ⊎ (suc r < d) → isFinSet (S.H (suc r) (S.K d))
    choose (inl (q , degree)) = EquivPresIsFinSet
      (compEquiv (S.rho d q , S.A d q dp range)
        (pathToEquiv (cong (λ n → S.H n (S.K d)) grade)))
      (isFinOrd→isFinSet (A.finiteOp q))
      where
      grade : d + q ≡ suc r
      grade = +-comm d q ∙ degree
      range : q < d
      range = ≤-+-cancelʳ {k = d}
        (subst (_≤ d + d) (cong suc (sym degree)) bound)
    choose (inr below) = isContr→isFinSet (zeroH (suc r) , λ x → sym
      (connected-zero r d (S.K d , 0ₖ d) (isConnectedEM {G' = ℤ/2} d) below x))
