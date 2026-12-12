{-# OPTIONS --safe #-}
module Hopf.FiniteClosureImage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinOrd; isFinSet→Discrete)
open import Cubical.Data.FinSet.DecidablePredicate using (isFinOrdSub; isDecProp≡')
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.SumFin as F
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary
open import Cubical.Functions.Surjection using (isSurjection)
import Cubical.HITs.PropositionalTruncation as PT

private variable ℓ ℓ' : Level

-- Fixed points of g ∘ f form a decidable subtype of X.  Its cardinal
-- and enumeration (not just their mere existence) come from isFinOrdSub.
finiteRetract : (X : Type ℓ) (ord : isFinOrd X) (Y : Type ℓ')
  (f : X → Y) (g : Y → X) (fg : ∀ y → f (g y) ≡ y) → isFinOrd Y
finiteRetract X ord Y f g fg = EquivPresIsFinOrd (isoToEquiv equivFix)
  (isFinOrdSub X ord Fix (λ x → isDecProp≡' X ord (g (f x)) x))
  where
  Fix : X → Type _
  Fix x = g (f x) ≡ x

  propFix : ∀ x → isProp (Fix x)
  propFix x = Discrete→isSet (isFinSet→Discrete (isFinOrd→isFinSet ord)) _ _

  equivFix : Iso (Σ X Fix) Y
  Iso.fun equivFix t = f (t .fst)
  Iso.inv equivFix y = g y , cong g (fg y)
  Iso.sec equivFix = fg
  Iso.ret equivFix t = Σ≡Prop propFix (t .snd)

-- Search the specified ordering. Only the impossible (empty search)
-- case eliminates a mere preimage, and its target is the empty type.
finiteDiscreteSurjection : (X : Type ℓ) (ord : isFinOrd X) (Y : Type ℓ')
  (disc : Discrete Y) (f : X → Y) → isSurjection f → isFinOrd Y
finiteDiscreteSurjection X (n , e) Y disc f onto =
  finiteRetract X (n , e) Y f (λ y → pick y .fst) (λ y → pick y .snd)
  where
  pick : (y : Y) → fiber f y
  pick y with F.DecΣ n (λ i → f (invEq e i) ≡ y) (λ i → disc _ y)
  ... | yes (i , p) = invEq e i , p
  ... | no none = Empty.rec (PT.rec Empty.isProp⊥
    (λ (x , p) → none (e .fst x , cong f (retEq e x) ∙ p)) (onto y))
