{-# OPTIONS --cubical --safe --guardedness #-}
module HSpaceHopfFibration where

-- Reuse the non-associative Hopf construction already needed by S7.
-- The sphere instance below fixes the original attaching-map indices.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport using (pathToIso)
open import Cubical.Data.Nat
open import Cubical.HITs.Join using (join)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.PropositionalTruncation
open import Cubical.Homotopy.HSpace using (HSpace)
open import Octonion.Double public using (module HopfNA)

-- The sphere indices are exactly those used by Hopf.Invariant.AttachingMap.
module At (k : ℕ) (h : HSpace (S₊∙ (suc k))) where
  private
    connected : (x y : S₊ (suc k)) → ∥ x ≡ y ∥₁
    connected = sphereElim k
      (λ _ → isProp→isOfHLevelSuc k (isPropΠ λ _ → squash₁))
      (sphereElim k (λ _ → isProp→isOfHLevelSuc k squash₁) ∣ refl ∣₁)

  module F = HopfNA h connected

  B : Type
  B = S₊ (2 + k)

  B∙ : Pointed ℓ-zero
  B∙ = S₊∙ (2 + k)

  P : B → Type
  P = F.Hopf

  T : Type
  T = Σ B P

  private
    dimension : suc (suc k + suc k) ≡ (3 + k + k)
    dimension = cong (suc ∘ suc) (+-suc k k)

    -- This direction keeps the inverse map definitionally equal to the
    -- explicit pushout-to-total map, so its basepoint computes directly.
    totalJoin : Iso T (join (S₊ (suc k)) (S₊ (suc k)))
    totalJoin = compIso
      (invIso (equivToIso (_ , F.isEquivTotalSpaceHopfPush→TotalSpace)))
      F.joinIso₁

  totalSphere : Iso T (S₊ (3 + k + k))
  totalSphere = compIso totalJoin
    (compIso (IsoSphereJoin (suc k) (suc k))
      (pathToIso (cong S₊ dimension)))

  attaching-map : S₊∙ (3 + k + k) →∙ S₊∙ (2 + k)
  fst attaching-map x = fst (Iso.inv totalSphere x)
  snd attaching-map = refl
