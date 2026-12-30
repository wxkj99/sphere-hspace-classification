{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Lifting where

open import Cohomology hiding (inl; inr; section)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Axiom.Choice using (FinSatAC)
open import Cubical.Data.Sigma using (fiberProjEquiv)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.Join as J
import Cubical.HITs.Truncation as Tr
open import Connectivity using (lower-connectivity)
open import Hopf.Descent
open import Hopf.Dimensions using (pow2)
open import Hopf.PrimaryFiber
open import HSpace.SquareGap using (Gap; gap-left)
open import Hopf.Squares using (componentH)

-- Finite choice gives connectivity at level m+2 and a simultaneous lift at level 1.
target-connected : ∀ j m → isConnected (2 + m) (B j m)
target-connected j m = isOfHLevelRespectEquiv 0
  (invEquiv (_ , FinSatAC (2 + m) (count j) (λ i → K (suc (fst i) + m))))
  (isContrΠ λ i → lower-connectivity (suc-≤-suc (suc-≤-suc ≤SumRight))
    (isConnectedEM {G' = ℤ/2} (suc (fst i) + m)))

compare-axes : ∀ {Y : Type} j m (f : Y → K m) (t : Y → K (suc m))
  → (∀ l → suc l < pow2 (suc j) → componentH m (suc l + m) ST.∣ f ∣₂
       ≡ ST.∣ (λ y → fst (axis-part m l) (t y)) ∣₂)
  → PT.∥ ((y : Y) → primary j m (f y) ≡ include j m (t y)) ∥₁
compare-axes {Y} j m f t h = PT.map (λ a y i l → a l i y)
  (invEq Tr.propTrunc≃Trunc1 (invEq (_ , FinSatAC 1 (count j) P)
    (λ i → fst Tr.propTrunc≃Trunc1 (Iso.fun ST.PathIdTrunc₀Iso (h (fst i) (index-bound j i))))))
  where
  P : Index j → Type
  P i = Path (Y → K (suc (fst i) + m))
    (λ y → primary j m (f y) i) (λ y → include j m (t y) i)

primary-lift : (k m : ℕ) (Y : Type)
  → Gap m (pow2 (suc k)) Y
  → (v : H m Y)
  → PT.∥ Σ[ g ∈ (Y → F k m) ] (pull m g (u k m) ≡ v) ∥₁
primary-lift k m Y gap = ST.elim (λ _ → isProp→isSet PT.squash₁) λ f →
  PT.map (λ a → (λ y → f y , a y) , refl)
    (compare-axes k m f (λ _ → O (suc m)) λ l b →
      gap-left gap (suc l) zero-<suc b _
      ∙ cong ST.∣_∣₂ (funExt λ _ → sym (snd (axis-part m l))))

fiber-elim : ∀ {X : Type} j m r → r ≤ m → isOfHLevel (suc r) X → (f : F j m → X)
  → ∀ y → f (f₀ j m) ≡ f y
fiber-elim j m r le h f = isConnectedPoint.elim r (lower-connectivity (suc-≤-suc le) connected)
  (λ y → isOfHLevelPath' r h _ _) (f₀ j m , refl)
  where
  connected : isConnected (suc m) (F j m)
  connected = connectedFunPresConnected (suc m) {f = p j m} (isConnectedEM m) λ x →
    isConnectedRetractFromIso _ (invIso (equivToIso (fiberProjEquiv (K m)
      (λ y → primary j m y ≡ b₀ j m) x))) (isConnectedPath (suc m) (target-connected j m) _ _)

-- The nullhomotopy on ΩB extends the class over the cone of ΩB → F.
module _ (k m : ℕ) where
  private
    r : (F k m , f₀ k m) →∙ EM∙ ℤ/2 m
    r = p k m , refl
    e : ΩB k m ≃ fiber (p k m) (0ₖ {G = ℤ/2} m)
    e = compEquiv (compPathlEquiv (primary₀ k m))
      (fiberProjEquiv (K m) (λ x → primary k m x ≡ b₀ k m) (0ₖ m))

    edge : isConnected (suc m) (ΩB k m)
    edge = isConnectedPath (suc m) (target-connected k m) (b₀ k m) (b₀ k m)

  opaque
    kernel→image : ∀ n → 1 ≤ m → 2 + n ≤ suc (m + m)
      → (η : H n (F k m)) → restrict k m n η ≡ zeroH n
      → PT.∥ Σ[ θ ∈ (K m → K n) ] (pull n (p k m) ST.∣ θ ∣₂ ≡ η) ∥₁
    kernel→image n pos bound = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → PT.squash₁))
      λ f q → PT.map (descend f) (Iso.fun ST.PathIdTrunc₀Iso q)
      where
      D : Iso (K m → K n) (J.fib-cofib r → K n)
      D = Extension.descent r e (suc m) m pos (isConnectedEM m) edge (2 + n) bound (hLevelEM ℤ/2 n)
      descend : (f : F k m → K n) → Path (ΩB k m → K n) (λ γ → f (ell k m γ)) (λ _ → 0ₖ n)
        → Σ[ θ ∈ (K m → K n) ] (pull n (p k m) ST.∣ θ ∣₂ ≡ ST.∣ f ∣₂)
      descend f h = Iso.inv D section , cong ST.∣_∣₂ (funExt λ x → funExt⁻ (Iso.sec D section) (inr x))
        where
        section : J.fib-cofib r → K n
        section (inl _) = 0ₖ n
        section (inr x) = f x
        section (push z i) = (sym (funExt⁻ h (invEq e z)) ∙ cong (λ a → f (fst a)) (secEq e z)) i
