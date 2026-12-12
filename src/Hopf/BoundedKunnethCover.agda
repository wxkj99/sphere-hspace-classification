{-# OPTIONS --safe #-}
module Hopf.BoundedKunnethCover where

open import Cubical.Foundations.Prelude hiding (Lift; lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (ΣPathP; Σ-cong-iso-snd; Σ-contractSnd)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
open import Hopf.BoundedKunnethConnectivity using (module Cover)

private
  -- A path in a homotopy fiber records exactly the usual based
  -- compatibility of the chosen null homotopy.
  square : {X : Type} {x y : X} (p q : x ≡ y)
    → Iso (PathP (λ i → p i ≡ y) q refl) (q ≡ p)
  square {x = x} p = J
    (λ y p → (q : x ≡ y) → Iso (PathP (λ i → p i ≡ y) q refl) (q ≡ p))
    (λ q → idIso) p

-- The bounded cover does not alter pointed maps from a source connected
-- through the relevant range. The forward map is the actual projection.
module Lift (a : ℕ) (A Y : Pointed₀) (connected : isConnected (suc a) (typ A)) where
  module Z = Cover (suc a) Y
  private
    point : Unit → typ A
    point _ = pt A
    Null : (A →∙ Y) → Type
    Null (f , p) = Σ[ H ∈ ((x : typ A) → Z.unit (f x) ≡ Z.unit (pt Y)) ]
      PathP (λ i → Z.unit (p i) ≡ Z.unit (pt Y)) (H (pt A)) refl

    evaluate : (f : A →∙ Y) → Iso
      ((x : typ A) → Z.unit (f .fst x) ≡ Z.unit (pt Y))
      (Z.unit (f .fst (pt A)) ≡ Z.unit (pt Y))
    evaluate f = compIso
      (elim.isIsoPrecompose point a
        (λ x → (Z.unit (f .fst x) ≡ Z.unit (pt Y)) ,
          isOfHLevelPath' a (Tr.isOfHLevelTrunc (suc a)) _ _)
        (isConnectedPoint a connected (pt A)))
      unit-evaluation
      where
      unit-evaluation : {X : Type} → Iso (Unit → X) X
      unit-evaluation .Iso.fun f = f tt
      unit-evaluation .Iso.inv x _ = x
      unit-evaluation .Iso.sec _ = refl
      unit-evaluation .Iso.ret f = funExt λ { tt → refl }

    unique-null : (f : A →∙ Y) → isContr (Null f)
    unique-null f = isOfHLevelRetractFromIso 0
      (Σ-cong-iso-snd (λ H → square (cong Z.unit (f .snd)) (H (pt A))))
      (equiv-proof (isoToIsEquiv (evaluate f)) (cong Z.unit (f .snd)))

    split : Iso (A →∙ Z.space) (Σ[ f ∈ (A →∙ Y) ] Null f)
    split .Iso.fun g = ((λ x → g .fst x .fst) , (λ i → g .snd i .fst)) ,
      (λ x → g .fst x .snd) , (λ i → g .snd i .snd)
    split .Iso.inv ((f , p) , H , q) .fst x = f x , H x
    split .Iso.inv ((f , p) , H , q) .snd i = p i , q i
    split .Iso.sec _ = refl
    split .Iso.ret _ = refl

    simple : (A →∙ Z.space) ≃ (A →∙ Y)
    simple = compEquiv (isoToEquiv split) (Σ-contractSnd unique-null)
    matches : simple .fst ≡ (λ g → Z.projection ∘∙ g)
    matches = funExt λ g → ΣPathP (refl , rUnit (cong fst (g .snd)))

  projection-equiv : isEquiv (λ (g : A →∙ Z.space) → Z.projection ∘∙ g)
  projection-equiv = subst isEquiv matches (simple .snd)

  mapping : Iso (A →∙ Z.space) (A →∙ Y)
  mapping = equivToIso (_ , projection-equiv)

  lift : (A →∙ Y) → A →∙ Z.space
  lift = Iso.inv mapping

  covers : (f : A →∙ Y) → Z.projection ∘∙ lift f ≡ f
  covers = Iso.sec mapping

  unique : (g : A →∙ Z.space) → lift (Z.projection ∘∙ g) ≡ g
  unique = Iso.ret mapping
