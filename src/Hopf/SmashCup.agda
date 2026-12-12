{-# OPTIONS --safe --lossy-unification #-}
module Hopf.SmashCup where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SmashProduct.Base using (Smash; basel; baser; proj; gluel; gluer)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH; cupH)
open import LW.CohCartan using (substH-β)

-- An actual external cup cocycle, including both collapsed axes. Its
-- class on the product computes to the ordinary external cup product.
module External (A B : Pointed₀) (n m t : ℕ) (grade : n +' m ≡ t)
  (f : A →∙ EM∙ ℤ/2 n) (g : B →∙ EM∙ ℤ/2 m) where

  Domain : Type
  Domain = Smash A B
  domain : Pointed₀
  domain = Domain , basel

  quotient : typ A × typ B → Domain
  quotient (x , y) = proj x y

  private
    cup : EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n +' m)
    cup = Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = n} {m = m}
    cast : EM ℤ/2 (n +' m) → EM ℤ/2 t
    cast = subst (EM ℤ/2) grade

  representative : Domain → EM ℤ/2 t
  representative basel = 0ₖ {G = ℤ/2} t
  representative baser = 0ₖ {G = ℤ/2} t
  representative (proj x y) = cast (cup (f .fst x) (g .fst y))
  representative (gluel x i) = (cong cast
    (cong (cup (f .fst x)) (g .snd) ∙ Raw.⌣ₖ-0ₖ {G'' = ℤ/2Ring} n m (f .fst x))
    ∙ E.subst-EM-0ₖ grade) i
  representative (gluer y i) = (cong cast
    (cong (λ v → cup v (g .fst y)) (f .snd) ∙ Raw.0ₖ-⌣ₖ {G'' = ℤ/2Ring} n m (g .fst y))
    ∙ E.subst-EM-0ₖ grade) i

  pointed : domain →∙ EM∙ ℤ/2 t
  pointed = representative , refl

  class : H t Domain
  class = ST.∣ representative ∣₂

  product-class : H t (typ A × typ B)
  product-class = subst (λ d → H d (typ A × typ B)) grade
    (cupH n m (pullH n fst ST.∣ f .fst ∣₂) (pullH m snd ST.∣ g .fst ∣₂))

  opaque
    restriction : pullH t quotient class ≡ product-class
    restriction = sym (substH-β (n +' m) t grade
      (λ xy → cup (f .fst (xy .fst)) (g .fst (xy .snd))))
