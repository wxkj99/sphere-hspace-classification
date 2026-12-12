{-# OPTIONS --lossy-unification #-}
module Hopf.FiberFiniteLoops where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSet×)
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; Iso-EM-ΩEM+1)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.Dimensions using (pow2; pow2-positive)
import Hopf.PrimaryFiber as S
import Hopf.FiberComparison as FC
import Hopf.FiberFiniteEM as EMFinite
import Hopf.FiberFiniteProduct as Product

private
  Bounded : (ℕ → Type) → ℕ → Type
  Bounded P j = (l : ℕ) → l ≤ j → P l

  head-zero : (P : ℕ → Type) → Iso (Bounded P zero) (P zero)
  head-zero P .Iso.fun f = f 0 ≤-refl
  head-zero P .Iso.inv x zero _ = x
  head-zero P .Iso.inv x (suc l) h = Empty.rec (¬-<-zero h)
  head-zero P .Iso.sec x = refl
  head-zero P .Iso.ret f i zero h = f 0 (isProp≤ ≤-refl h i)
  head-zero P .Iso.ret f i (suc l) h = Empty.rec
    {A = Iso.inv (head-zero P) (f 0 ≤-refl) (suc l) h ≡ f (suc l) h} (¬-<-zero h) i

  head-tail : (P : ℕ → Type) (j : ℕ)
    → Iso (Bounded P (suc j)) (P 0 × Bounded (λ l → P (suc l)) j)
  head-tail P j .Iso.fun f = f 0 zero-≤ , λ l h → f (suc l) (suc-≤-suc h)
  head-tail P j .Iso.inv (x , xs) zero _ = x
  head-tail P j .Iso.inv (x , xs) (suc l) h = xs l (pred-≤-pred h)
  head-tail P j .Iso.sec (x , xs) i = x , λ l h → xs l (isProp≤ (pred-≤-pred (suc-≤-suc h)) h i)
  head-tail P j .Iso.ret f i zero h = f 0 (isProp≤ zero-≤ h i)
  head-tail P j .Iso.ret f i (suc l) h = f (suc l) (isProp≤ (suc-≤-suc (pred-≤-pred h)) h i)

  finite-bounded : (m n j : ℕ) (bound : suc n ≤ m + m) (positive : 2 ≤ n)
    (P : ℕ → Pointed₀) (connected : (l : ℕ) → isConnected (suc m) (typ (P l)))
    → ((l : ℕ) → isFinSet (S.H n (typ (P l))))
    → isFinSet (S.H n (Bounded (λ l → typ (P l)) j))
  finite-bounded m n zero bound positive P connected finite =
    EquivPresIsFinSet (E.coHomEquiv n (head-zero (λ l → typ (P l))) .fst) (finite 0)
  finite-bounded m n (suc j) bound positive P connected finite =
    EquivPresIsFinSet (E.coHomEquiv n (head-tail (λ l → typ (P l)) j) .fst)
      (EquivPresIsFinSet (isoToEquiv (invIso Split.cohomology))
        (isFinSet× (_ , finite 0)
          (_ , finite-bounded m n j bound positive (λ l → P (suc l))
            (λ l → connected (suc l)) (λ l → finite (suc l)))))
    where
    Tail : Pointed₀
    Tail = Bounded (λ l → typ (P (suc l))) j , λ l _ → pt (P (suc l))
    tail-connected : isConnected (suc m) (typ Tail)
    tail-connected = FC.finite-target-connected (suc m) j
      (λ l → typ (P (suc l))) (λ l → connected (suc l))
    module Split = Product.At m n bound positive (P 0) Tail (connected 0) tail-connected

  loops-product : (j m : ℕ) → Iso (S.ΩB j m)
    (Bounded (λ l → 0ₖ {G = ℤ/2} (m + pow2 l) ≡ 0ₖ (m + pow2 l)) j)
  loops-product j m .Iso.fun γ l h i = γ i l h
  loops-product j m .Iso.inv xs i l h = xs l h i
  loops-product j m .Iso.sec xs = refl
  loops-product j m .Iso.ret γ = refl

opaque
  finite : (j m n : ℕ) → 1 ≤ m → 2 ≤ n → suc n ≤ m + m
    → isFinSet (S.H n (S.ΩB j m))
  finite j zero n bad positive bound = Empty.rec (¬-<-zero bad)
  finite j (suc m) n mp positive bound =
    EquivPresIsFinSet (E.coHomEquiv n (loops-product j (suc m)) .fst)
      (finite-bounded (suc m) n j bound positive P connected each)
    where
    d : ℕ → ℕ
    d l = m + pow2 l
    lower : (l : ℕ) → suc m ≤ d l
    lower l = subst (_≤ d l) (+-suc m 0 ∙ cong suc (+-zero m))
      (≤-+-≤ ≤-refl (pow2-positive l))
    P : ℕ → Pointed₀
    P l = (0ₖ {G = ℤ/2} (suc (d l)) ≡ 0ₖ (suc (d l))) , refl
    connected : (l : ℕ) → isConnected (suc (suc m)) (typ (P l))
    connected l = isConnectedRetractFromIso (suc (suc m))
      (invIso (Iso-EM-ΩEM+1 {G = ℤ/2} (d l)))
      (FC.lower-connectivity (suc-≤-suc (lower l)) (isConnectedEM {G' = ℤ/2} (d l)))
    each : (l : ℕ) → isFinSet (S.H n (typ (P l)))
    each l = EquivPresIsFinSet
      (E.coHomEquiv n (invIso (Iso-EM-ΩEM+1 {G = ℤ/2} (d l))) .fst)
      (EMFinite.finite (d l) n (≤-trans mp (lower l))
        (≤-trans ≤-sucℕ positive) (≤-trans bound (≤-+-≤ (lower l) (lower l))))
