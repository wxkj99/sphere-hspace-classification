module Hopf.SuspendedDetectorLift where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP; isConnectedSubtr)
open import Hopf.FiniteLifts using (finite-choice)
open import Hopf.SquareStability using (sqClass)
open import Hopf.Dimensions using (pow2; pow2-positive)
import Hopf.PrimaryFiber as S
import Cubical.Cohomology.EilenbergMacLane.Base as E

private
  conn : ∀ {n m} → n ≤ m → isConnected (suc n) (S.K m)
  conn {n} {m} le with suc-≤-suc le
  ... | r , path = isConnectedSubtr (suc n) r
    (subst (λ t → isConnected t (S.K m)) (sym path) (isConnectedEM {G' = ℤ/2} m))

  inhabit : ∀ {T : Type} → isConnected 1 T → PT.∥ T ∥₁
  inhabit c = Iso.inv Tr.propTruncTrunc1Iso (fst c)

-- Only the specified primary squares on v must vanish, not the whole
-- cohomology of the test space. Each nullhomotopy is chosen together
-- with its basepoint square, in one finite propositional truncation.
module At (k m : ℕ) (positive : 1 ≤ m) (X : Pointed₀) where
  private
    Y = typ X
    z = pt X

  Vanishing : S.H m Y → Type
  Vanishing v = (l : ℕ) → l ≤ k → sqClass m (pow2 l) v ≡ E.0ₕ (m + pow2 l) {G = ℤ/2}

  PointedLift : S.H m Y → Type
  PointedLift v = Σ[ g ∈ (X →∙ (S.F k m , S.f₀ k m)) ] S.pull m (fst g) (S.u k m) ≡ v

  pointed-lift : (v : S.H m Y) → Vanishing v → PT.∥ PointedLift v ∥₁
  pointed-lift = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁)) on-reps
    where
    on-reps : (f : Y → S.K m) → Vanishing ST.∣ f ∣₂ → PT.∥ PointedLift ST.∣ f ∣₂ ∥₁
    on-reps f van = PT.rec PT.squash₁ with-point (inhabit (isConnectedPath 1 (conn positive) _ _))
      where
      with-point : (p : f z ≡ 0ₖ {G = ℤ/2} m) → PT.∥ PointedLift ST.∣ f ∣₂ ∥₁
      with-point p = PT.map assemble (finite-choice k Coord each)
        where
        deg : ℕ → ℕ
        deg l = m + pow2 l
        sq : (l : ℕ) → (S.K m , 0ₖ {G = ℤ/2} m) →∙ (S.K (deg l) , 0ₖ {G = ℤ/2} (deg l))
        sq l = S.s (pow2 l) m
        Null : ℕ → Type
        Null l = (λ y → fst (sq l) (f y)) ≡ (λ _ → 0ₖ {G = ℤ/2} (deg l))
        Cell : ∀ l → Null l → Type
        Cell l N = PathP (λ i → fst (sq l) (p i) ≡ 0ₖ {G = ℤ/2} (deg l)) (λ j → N j z) (snd (sq l))
        Coord : ℕ → Type
        Coord l = Σ (Null l) (Cell l)
        each : (l : ℕ) → l ≤ k → PT.∥ Coord l ∥₁
        each l bound = PT.rec PT.squash₁ (λ N → PT.map (N ,_)
          (inhabit (isConnectedPathP 1 {A = λ i → fst (sq l) (p i) ≡ 0ₖ {G = ℤ/2} (deg l)}
            (isConnectedPath 2 (conn {n = 2} {m = deg l} (≤-+-≤ positive (pow2-positive l))) _ _) (λ j → N j z) (snd (sq l)))))
          (Iso.fun ST.PathIdTrunc₀Iso (van l bound))
        assemble : (C : (l : ℕ) → l ≤ k → Coord l) → PointedLift ST.∣ f ∣₂
        assemble C = (g , based) , refl
          where
          g : Y → S.F k m
          g y = f y , λ j l b → C l b .fst j y
          based : g z ≡ S.f₀ k m
          based i = p i , λ j l b → C l b .snd i j
