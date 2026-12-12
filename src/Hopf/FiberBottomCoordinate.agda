{-# OPTIONS --safe --lossy-unification #-}
module Hopf.FiberBottomCoordinate where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; fiberProjIso)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Foundations.HLevels
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
import Cubical.Data.Empty as Empty
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; Iso-EM-ΩEM+1)
open import Hopf.Dimensions using (pow2; pow2-positive)
import Hopf.FiberComparison as Fiber

private
  Bounded : (ℕ → Type) → ℕ → Type
  Bounded P j = (l : ℕ) → l ≤ j → P l

  head-zero : (P : ℕ → Type) → Iso (Bounded P zero) (P zero)
  head-zero P .Iso.fun f = f 0 ≤-refl
  head-zero P .Iso.inv x zero _ = x
  head-zero P .Iso.inv x (suc l) h = Empty.rec (¬-<-zero h)
  head-zero P .Iso.sec x = refl
  head-zero P .Iso.ret f i zero h = f 0 (isProp≤ ≤-refl h i)
  head-zero P .Iso.ret f i (suc l) h = Empty.rec {A = Iso.inv (head-zero P) (f 0 ≤-refl) (suc l) h ≡ f (suc l) h} (¬-<-zero h) i

  head-tail : (P : ℕ → Type) (j : ℕ)
    → Iso (Bounded P (suc j)) (P 0 × Bounded (λ l → P (suc l)) j)
  head-tail P j .Iso.fun f = f 0 zero-≤ , λ l h → f (suc l) (suc-≤-suc h)
  head-tail P j .Iso.inv (x , xs) zero _ = x
  head-tail P j .Iso.inv (x , xs) (suc l) h = xs l (pred-≤-pred h)
  head-tail P j .Iso.sec (x , xs) i = x , λ l h → xs l (isProp≤ (pred-≤-pred (suc-≤-suc h)) h i)
  head-tail P j .Iso.ret f i zero h = f 0 (isProp≤ zero-≤ h i)
  head-tail P j .Iso.ret f i (suc l) h = f (suc l) (isProp≤ (suc-≤-suc (pred-≤-pred h)) h i)

  projection-connected : (k j : ℕ) (P : ℕ → Type)
    → ((l : ℕ) → isConnected k (P (suc l)))
    → isConnectedFun k (λ (f : Bounded P j) → f 0 zero-≤)
  projection-connected k zero P connected = subst (isConnectedFun k)
    (funExt λ f → cong (f 0) (isProp≤ ≤-refl zero-≤))
    (isEquiv→isConnected _ (isoToIsEquiv (head-zero P)) k)
  projection-connected k (suc j) P connected = isConnectedComp fst (Iso.fun (head-tail P j)) k
    (λ x → isConnectedRetractFromIso k (invIso (fiberProjIso (P 0) (λ _ → T) x)) tail-connected)
    (isEquiv→isConnected _ (isoToIsEquiv (head-tail P j)) k)
    where
    T = Bounded (λ l → P (suc l)) j
    tail-connected : isConnected k T
    tail-connected = Fiber.finite-target-connected k j (λ l → P (suc l)) connected

module At (j m : ℕ) where
  B = Fiber.EMTargets j m
  ΩB = Ω B .fst
  first : B →∙ EM∙ ℤ/2 (m + 1)
  first = (λ b → b 0 zero-≤) , refl

  opaque
    first-connected : isConnectedFun (3 + m) (first .fst)
    first-connected = projection-connected (3 + m) j (λ l → EM ℤ/2 (m + pow2 l))
      (λ l → Fiber.lower-connectivity (suc-≤-suc (weight-bound l))
        (isConnectedEM {G' = ℤ/2} (m + pow2 (suc l))))
      where
      weight-bound : (l : ℕ) → 2 + m ≤ m + pow2 (suc l)
      weight-bound l = subst (_≤ m + pow2 (suc l))
        (+-suc m 1 ∙ cong suc (+-suc m 0 ∙ cong suc (+-zero m)))
        (≤-+-≤ ≤-refl (≤-+-≤ (pow2-positive l) (pow2-positive l)))

  degree : suc m ≡ m + 1
  degree = sym (+-suc m zero ∙ cong suc (+-zero m))

  β : B →∙ EM∙ ℤ/2 (suc m)
  β = subst (λ n → B →∙ EM∙ ℤ/2 n) (sym degree) first

  opaque
    β-connected : isConnectedFun (3 + m) (β .fst)
    β-connected = subst {A = Σ[ n ∈ ℕ ] (B →∙ EM∙ ℤ/2 n)} (λ { (n , f) → isConnectedFun (3 + m) (f .fst) })
      (λ i → sym degree i , subst-filler (λ n → B →∙ EM∙ ℤ/2 n) (sym degree) first i)
      first-connected

  head : ΩB → EM ℤ/2 m
  head γ = Iso.inv (Iso-EM-ΩEM+1 {G = ℤ/2} m) (Ω→ β .fst γ)

  opaque
    head-connected : isConnectedFun (2 + m) head
    head-connected = isConnectedComp (Iso.inv (Iso-EM-ΩEM+1 {G = ℤ/2} m)) (Ω→ β .fst) (2 + m)
      (isEquiv→isConnected _ (isoToIsEquiv (invIso (Iso-EM-ΩEM+1 {G = ℤ/2} m))) (2 + m))
      (isConnectedΩ→ (2 + m) β β-connected)


  opaque
    loops-connected : isConnected (suc m) ΩB
    loops-connected = isConnectedFun→isConnected (suc m)
      (isConnectedComp (λ _ → tt) head (suc m)
        (isConnected→isConnectedFun (suc m) (isConnectedEM {G' = ℤ/2} m))
        (isConnectedFun≤ (suc m) (2 + m) head ≤-sucℕ head-connected))

  opaque
    below : (r : ℕ) → suc r < m → (x : Coh.coHom (suc r) ℤ/2 ΩB)
      → x ≡ Coh.0ₕ (suc r) {G = ℤ/2}
    below r bound = Coh.coHomPointedElim r refl
      (λ _ → ST.squash₂ _ _) λ f based → cong ST.∣_∣₂ (funExt (null f based))
      where
      n : ℕ
      n = suc r
      point : Unit → ΩB
      point _ = refl
      connected : isConnectedFun (suc n) point
      connected = isConnectedFun≤ (suc n) m point bound
        (isConnectedPoint m loops-connected refl)
      null : (f : ΩB → EM ℤ/2 n) → f refl ≡ 0ₖ {G = ℤ/2} n
        → (x : ΩB) → f x ≡ 0ₖ {G = ℤ/2} n
      null f based = Iso.inv (elim.isIsoPrecompose point (suc n)
        (λ x → (f x ≡ 0ₖ {G = ℤ/2} n) ,
          isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _) connected) (λ _ → based)
