{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethCohomologyBasis where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Data.FinData.FiniteChoice using (choice)
open import Cubical.Data.FinSet.Base using (isFinSet)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.AdemRows using (doubleH)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BoundedKunnethEvaluation using (K)
open import Hopf.BoundedKunnethExternal using (pointed-representative)
import Hopf.BoundedKunnethBasis as Basis

space : (n : ℕ) (X : Type) → Space
Space.C (space n X) = E.coHom n ℤ/2 X
Space.z (space n X) = E.0ₕ n
Space._⊞_ (space n X) = E._+ₕ_ {n = n} {G = ℤ/2}
Space.unit (space n X) = E.lUnitₕ n
Space.comm (space n X) = E.commₕ n
Space.assoc (space n X) = E.assocₕ n
Space.double (space n X) = doubleH n

module At (X : Pointed₀) (n : ℕ) where
  module L = Basis.Linear (space n (typ X))
  record PointedBasis : Type where
    field
      count : ℕ
      β : Fin count → X →∙ K n
    row : Fin count → E.coHom n ℤ/2 (typ X)
    row i = ST.∣ β i .fst ∣₂
    linear = L.sum count row
    field
      equivalent : isEquiv linear

  opaque
    from-finite : 1 ≤ n → isFinSet (E.coHom n ℤ/2 (typ X)) → PT.∥ PointedBasis ∥₁
    from-finite positive finite = PT.rec PT.squash₁ choose (L.finite-basis finite)
      where
      choose : L.Basis → PT.∥ PointedBasis ∥₁
      choose b = PT.map build (choice Representatives
        (λ i → pointed-representative X n positive (L.Basis.row b i)))
        where
        Representatives : Fin (L.Basis.dimension b) → Type
        Representatives i = Σ[ f ∈ (X →∙ K n) ] (ST.∣ f .fst ∣₂ ≡ L.Basis.row b i)
        build : ((i : Fin (L.Basis.dimension b)) → Representatives i) → PointedBasis
        PointedBasis.count (build representatives) = L.Basis.dimension b
        PointedBasis.β (build representatives) i = representatives i .fst
        PointedBasis.equivalent (build representatives) =
          subst (λ row → isEquiv (L.sum (L.Basis.dimension b) row))
            (sym (funExt λ i → representatives i .snd)) (L.Basis.equivalent b)
