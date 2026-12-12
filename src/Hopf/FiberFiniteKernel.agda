{-# OPTIONS --safe --lossy-unification #-}
module Hopf.FiberFiniteKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (isContr-Hⁿ⁺¹[Unit,G])
import Hopf.FiberBottomConnecting as Connecting

-- Exactness gives an actual equivalence when restriction is injective.
-- The propositional image witnesses are eliminated only into its fibers,
-- whose propositionality follows from this injectivity.
module At (X B : Pointed₀) (a : X →∙ B) (r : ℕ) where
  n = suc r
  module T = Connecting.At X B a n
  open T.C using (F; ΩB; ell)
  private
    H : Type → Type
    H = E.coHom n ℤ/2
    restrict : H F → H ΩB
    restrict = E.coHomFun n ell
    z : H ΩB
    z = E.0ₕ n
  Kernel = fiber T.δ (E.0ₕ (suc n))

  module Injective (mono : (x y : H F) → restrict x ≡ restrict y → x ≡ y) where
    private
      unique : (ζ : H ΩB) → isProp (fiber restrict ζ)
      unique ζ (x , p) (y , q) = Σ≡Prop (λ _ → ST.squash₂ _ _) (mono x y (p ∙ sym q))

      preimage : (ζ : Kernel) → fiber restrict (ζ .fst)
      preimage (ζ , p) = PT.rec (unique ζ) choose (T.M.Ker-d⊂Im-Δ n ζ p)
        where
        choose : Σ[ xy ∈ (H Unit Cubical.Data.Sigma.× H F) ] (T.M.Δ n .fst xy ≡ ζ)
          → fiber restrict ζ
        choose ((α , η) , represents) = η , sym (T.difference-zero η)
          ∙ cong (λ h → T.M.Δ n .fst (h , η)) (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} r .snd α)
          ∙ represents

    opaque
      cohomology : Iso (H F) Kernel
      cohomology .Iso.fun η = restrict η , T.restriction-zero η
      cohomology .Iso.inv ζ = preimage ζ .fst
      cohomology .Iso.sec ζ = Σ≡Prop (λ _ → ST.squash₂ _ _) (preimage ζ .snd)
      cohomology .Iso.ret η = mono _ _ (preimage (restrict η , T.restriction-zero η) .snd)
