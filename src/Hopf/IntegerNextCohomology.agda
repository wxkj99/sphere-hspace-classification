{-# OPTIONS --safe --lossy-unification #-}
module Hopf.IntegerNextCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.Join as Join
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; Iso-EM-ΩEM+1)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import LW.CohBase using (H; pullH)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.FiberComparison using (join-connectivity)
open import Hopf.StableRecognitionBoundary using (cohom-injective)
open import Bott.Coh.K2 using (K2-odd)

K : ℕ → Type
K = EM ℤAbGroup

-- The same Ganea comparison works for integral Eilenberg--Mac Lane
-- spaces. Only its connectivity is needed, so no square compatibility
-- or Cartan--Serre calculation enters the argument.
module Comparison (m : ℕ) where
  Y = EM∙ ℤAbGroup (suc m)
  f : (Unit , tt) →∙ Y
  f = (λ _ → Y .snd) , refl
  L = Iso-EM-ΩEM+1 {G = ℤAbGroup} m

  model : Iso (Susp (K m)) (Join.fib-cofib f)
  Iso.fun model north = inr tt
  Iso.fun model south = inl tt
  Iso.fun model (merid x i) = push (tt , Iso.fun L x) (~ i)
  Iso.inv model (inl _) = south
  Iso.inv model (inr _) = north
  Iso.inv model (push (_ , p) i) = merid (Iso.inv L p) (~ i)
  Iso.sec model (inl _) = refl
  Iso.sec model (inr _) = refl
  Iso.sec model (push (_ , p) i) j = push (tt , Iso.sec L p j) i
  Iso.ret model north = refl
  Iso.ret model south = refl
  Iso.ret model (merid x i) j = merid (Iso.ret L x j) i

  cmp : Susp (K m) → K (suc m)
  cmp x = Join.GaneaMap f (Iso.fun model x)
  bound = suc m + suc m

  opaque
    connected : isConnectedFun bound cmp
    connected = isConnectedComp (Join.GaneaMap f) (Iso.fun model) bound conn
      (isEquiv→isConnected _ (isoToIsEquiv model) bound)
      where
      loops : isConnected (suc m) (Ω Y .fst)
      loops = isConnectedRetractFromIso (suc m) (invIso L) (isConnectedEM m)
      fib : isConnected (suc m) (fiber (f .fst) (Y .snd))
      fib = isConnectedRetract (suc m) snd (λ p → tt , p) (λ _ → refl) loops
      at-base : isConnected bound (Join.GaneaFib f)
      at-base = isConnectedRetractFromIso bound (Join.GaneaIso f)
        (join-connectivity (suc m) (suc m) fib loops)
      path : isConnected 2 (Y .fst)
      path = isConnectedSubtr 2 m (subst (λ n → isConnected n (Y .fst))
        (+-comm 2 m) (isConnectedEM (suc m)))
      conn : isConnectedFun bound (Join.GaneaMap f)
      conn x = Tr.rec {n = 1} isPropIsContr
        (λ p → subst (λ z → isConnected bound (fiber (Join.GaneaMap f) z)) p at-base)
        (isConnectedPath 1 path (Y .snd) x .fst)

    reflect : 1 ≤ m → (x y : H (suc (suc m)) (K (suc m)))
      → pullH (suc (suc m)) cmp x ≡ pullH (suc (suc m)) cmp y → x ≡ y
    reflect positive = cohom-injective (suc (suc m)) cmp
      (isConnectedFun≤ (suc (suc (suc m))) bound cmp le connected)
      where
      le : suc (suc (suc m)) ≤ bound
      le = subst (suc (suc (suc m)) ≤_) (sym (cong suc (+-suc m m)))
        (suc-≤-suc (suc-≤-suc (≤-+-≤ positive ≤-refl)))

Vanishes : ℕ → Type
Vanishes n = (x : H (suc n) (K n)) → x ≡ zeroH (suc n)

opaque
  step : (n : ℕ) → 1 ≤ n → Vanishes n → Vanishes (suc n)
  step n positive previous x = Comparison.reflect n positive x (zeroH _)
    (sym (secEq equiv v) ∙ cong (equiv .fst) (previous (invEq equiv v))
      ∙ IsGroupHom.pres1 (suspensionEquiv n (EM∙ ℤAbGroup n) .snd))
    where
    v : H (suc (suc n)) (Susp (K n))
    v = pullH (suc (suc n)) (Comparison.cmp n) x
    equiv : H (suc n) (K n) ≃ H (suc (suc n)) (Susp (K n))
    equiv = suspensionEquiv n (EM∙ ℤAbGroup n) .fst

  above-two : (k : ℕ) → Vanishes (k + 2)
  above-two zero = K2-odd ℤ/2CommRing 1
  above-two (suc k) = step (k + 2) (≤-trans (1 , refl) ≤SumRight) (above-two k)

  vanishes : (n : ℕ) → 2 ≤ n → Vanishes n
  vanishes n (k , p) = subst Vanishes p (above-two k)
