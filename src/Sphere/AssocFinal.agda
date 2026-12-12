{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
-- Final assembly: LW Steenrod squares satisfy SqAxioms, hence the associator.
-- Parameters (to be discharged): z₁ (Sq⁰ = id in degree 1) and the Adem instance A5 for SqH.
module Sphere.AssocFinal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ)
open import Reduction.Associativity using (TotalAssoc)
open import LW.CohBase using (SqH ; SqH-natural ; SqH-top)
open import LW.AdemParameters using (ZeroOne)
import LW.Stable as St
open import Sphere.WhiteheadSquareAxioms using (SqAxioms ; SqAxioms-intro)
open import Sphere.EndgameClosed using (assoc-from-SqAxioms)

module _ (z₁ : ZeroOne ℓ-zero)
  (a5 : {Z : Type₀} (x : _)
      → _+ₕ_ {n = 11} {A = Z}
          (_+ₕ_ {n = 11} {A = Z}
            (SqH {Z = Z} 10 1 (9 , refl) (SqH {Z = Z} 6 4 (2 , refl) x))
            (SqH {Z = Z} 9 2 (7 , refl) (SqH {Z = Z} 6 3 (3 , refl) x)))
          (SqH {Z = Z} 7 4 (3 , refl) (SqH {Z = Z} 6 1 (5 , refl) x))
        ≡ 0ₕ 11) where

  LW-SqAxioms : SqAxioms
  LW-SqAxioms = SqAxioms-intro (λ {Z} → SqH {Z = Z})
    (λ f n i p x → SqH-natural n i p f x)
    (λ n x → SqH-top n x)
    (St.stable z₁)
    a5

  assoc-from-LW : ∥ TotalAssoc ∥₁
  assoc-from-LW = assoc-from-SqAxioms LW-SqAxioms

-- z₁ discharged by LW.SqZeroZeroth (Sq⁰ = id in degree 1).
open import LW.SqZeroZeroth using (SqH-zero-deg1)

module WithA5
  (a5 : {Z : Type₀} (x : _)
      → _+ₕ_ {n = 11} {A = Z}
          (_+ₕ_ {n = 11} {A = Z}
            (SqH {Z = Z} 10 1 (9 , refl) (SqH {Z = Z} 6 4 (2 , refl) x))
            (SqH {Z = Z} 9 2 (7 , refl) (SqH {Z = Z} 6 3 (3 , refl) x)))
          (SqH {Z = Z} 7 4 (3 , refl) (SqH {Z = Z} 6 1 (5 , refl) x))
        ≡ 0ₕ 11) where
  assoc : ∥ TotalAssoc ∥₁
  assoc = assoc-from-LW SqH-zero-deg1 a5

-- A5 discharged by LW.AdemClosed. Unconditional associativity.
open import LW.AdemClosed using (A5-LW)

CD-associator : ∥ TotalAssoc ∥₁
CD-associator = WithA5.assoc A5-LW
