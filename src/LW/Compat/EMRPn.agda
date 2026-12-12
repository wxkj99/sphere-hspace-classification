-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/Homotopy/EilenbergMacLane/Order2.agda
-- Adapted to our library version.
{-# OPTIONS --safe --lossy-unification #-}
module LW.Compat.EMRPn where

open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.Base as EM
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Homotopy.EilenbergMacLane.CupProductTensor
  renaming (_⌣ₖ_ to _⌣ₖ⊗_ ; ⌣ₖ-0ₖ to ⌣ₖ-0ₖ⊗ ; 0ₖ-⌣ₖ to 0ₖ-⌣ₖ⊗)
open import Cubical.Homotopy.EilenbergMacLane.GradedCommTensor
  hiding (⌣ₖ-comm)

open import Cubical.Homotopy.Loopspace

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv

open import Cubical.Functions.Embedding

open import Cubical.Data.Nat renaming (_+_ to _+ℕ_ ; elim to ℕelim)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin
open import Cubical.Data.Fin.Arithmetic
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥

open import Cubical.HITs.EilenbergMacLane1
open import Cubical.HITs.Susp
open import Cubical.HITs.Truncation as TR
open import Cubical.HITs.RPn.Base

open import Cubical.Algebra.CommRing.Base
open import Cubical.Algebra.Group.Instances.IntMod
open import Cubical.Algebra.AbGroup.Instances.IntMod
open import Cubical.Algebra.CommRing.Instances.IntMod
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.TensorProduct

open AbGroupStr
open PlusBis

open import LW.Compat.RPn
open import LW.Compat.Bool
open import Cubical.Homotopy.EilenbergMacLane.Order2

-- EM 1 ℤ/2 ≃ RP∞'
EM₁-ℤ/2→RP∞'-emloop : (g : ℤ/2 .fst) → RP∞'∙ ℓ-zero ≡ RP∞'∙ ℓ-zero
EM₁-ℤ/2→RP∞'-emloop (zero , p) = refl
EM₁-ℤ/2→RP∞'-emloop (suc zero , p) = Σ≡Prop (isPropIsRP∞ ℓ-zero) (ua notEquiv)

EM₁-ℤ/2→RP∞' : EM ℤ/2 1 → RP∞' ℓ-zero
EM₁-ℤ/2→RP∞' =
  elimGroupoid _ (λ _ → isGroupoidRP∞') (RP∞'∙ ℓ-zero)
    EM₁-ℤ/2→RP∞'-emloop
    λ g h → ΣSquareSet (λ _ → isProp→isSet (isPropIsRP∞ ℓ-zero _))
      (coh g h)
  where
  coh : (g h : ℤ/2 .fst)
    → Square refl (cong fst (EM₁-ℤ/2→RP∞'-emloop h))
             (cong fst (EM₁-ℤ/2→RP∞'-emloop g))
             (cong fst (EM₁-ℤ/2→RP∞'-emloop (g +ₘ h)))
  coh = ℤ/2-elim (ℤ/2-elim refl λ i j → ua notEquiv (i ∧ j))
                 (ℤ/2-elim (λ i j → ua notEquiv i)
                           ((λ i j → ua notEquiv (~ j ∧ i)) ▷ sym help))
    where
    help : ua notEquiv ≡ sym (ua notEquiv)
    help = cong ua (Σ≡Prop isPropIsEquiv (funExt (CasesBool true refl refl)))
          ∙ uaInvEquiv notEquiv
