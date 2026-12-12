{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelF2ProductNonzero where

-- The implemented integral product of two nonzero lowest F2 EM
-- classes is nonzero.  The proof uses the already computed ordinary
-- mapping-type cup at the one-point space.  It needs no identification
-- of the sphere-evaluation orientation with a loop-coordinate choice.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-zero; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup using (AbGroupStr; AbGroupIso; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Ring.Base using (RingStr)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; compGroupIso; GroupIso→GroupHom; GroupEquiv→GroupIso)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; πIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Ordinary
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Output
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCoefficientCup as Cup
import Hopf.StableRecognitionBorelCupScalarNaturality as ScalarCup
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingProductCup as Computation
import Hopf.StableRecognitionBorelMappingCupSelected as Selected

private
  module Field = Cup.At ℤ/2 ℤ/2 ℤ/2 ScalarCup.field-tensor
  module M = Mapping.At Unit
  module Cast = Selected.At Unit

  _·₂_ : fst ℤ/2 → fst ℤ/2 → fst ℤ/2
  _·₂_ = RingStr._·_ (snd ℤ/2Ring)

unit-coordinate : AbGroupIso (Cohomology.coHomGr 0 ℤ/2 Unit) ℤ/2
Iso.fun (fst unit-coordinate) = ST.rec (AbGroupStr.is-set (snd ℤ/2)) (λ f → f tt)
Iso.inv (fst unit-coordinate) c = ST.∣ (λ _ → c) ∣₂
Iso.sec (fst unit-coordinate) c = refl
Iso.ret (fst unit-coordinate) = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (funExt λ { tt → refl }))
snd unit-coordinate = makeIsGroupHom (ST.elim2
  (λ _ _ → isProp→isSet (AbGroupStr.is-set (snd ℤ/2) _ _)) (λ _ _ → refl))

unit-cup : (x y : Cohomology.coHom 0 ℤ/2 Unit)
  → Iso.fun (fst unit-coordinate) (Ordinary._⌣_ {G'' = ℤ/2Ring} {n = 0} {m = 0} x y)
    ≡ Iso.fun (fst unit-coordinate) x ·₂ Iso.fun (fst unit-coordinate) y
unit-cup = ST.elim2 (λ _ _ → isProp→isSet (AbGroupStr.is-set (snd ℤ/2) _ _)) (λ _ _ → refl)

constant : (q : ℕ) → EM∙ ℤ/2 q ≃∙ Mapping.Mapping Unit q
constant q = isoToEquiv (iso (λ x _ → x) (λ f → f tt)
  (λ f → funExt λ { tt → refl }) (λ _ → refl)) , refl

cast-equivalence : {q r : ℕ} (p : q ≡ r)
  → Mapping.Mapping Unit q ≃∙ Mapping.Mapping Unit r
fst (cast-equivalence p) = equivΠCod λ _ → pathToEquiv (cong (EM ℤ/2) p)
snd (cast-equivalence p) = snd (Cast.cast p)

private
  nonzero-coordinate : {G : Group ℓ-zero} (e : GroupIso G (AbGroup→Group ℤ/2))
    (x : fst G) → ¬ (x ≡ GroupStr.1g (snd G)) → Iso.fun (fst e) x ≡ one2
  nonzero-coordinate e x nonzero = Scalars.nonzero-one (Iso.fun (fst e) x)
    (λ p → nonzero (isoFunInjective (fst e) _ _
      (p ∙ sym (IsGroupHom.pres1 (snd e)))))

module InDegree (n j a b : ℕ) where
  X Y Z : Pointed₀
  X = EM∙ ℤ/2 a
  Y = EM∙ ℤ/2 b
  Z = EM∙ ℤ/2 (a +' b)

  module P = Pairing.At X Y Z (Field.smash a b) n j

  NonzeroProduct : Type
  NonzeroProduct = (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
    → ¬ (x ≡ GroupStr.1g (snd (πGr (suc n) X)))
    → ¬ (y ≡ GroupStr.1g (snd (πGr (suc j) Y)))
    → ¬ (P.product x y ≡ GroupStr.1g (snd (πGr (suc P.degree) Z)))

module NativeDegree (n j : ℕ) where
  private
    k = suc (suc n)
    m = Mapping.height (suc j) zero
    a = Mapping.height k zero
    b = suc m
    right-degree = sym (Computation.height-successor (suc j) zero)
    module I = InDegree n j a b
    module S = Native.At Unit a b
    module P = Pairing.At S.X S.Y S.Z S.smash n j
    module C = Computation.At Unit m n j zero zero right-degree
    left-map = ≃∙map (constant a)
    right-map = ≃∙map (constant b)
    target-map = ≃∙map (constant (a +' b))
    homogeneous : isHomogeneous S.Z
    homogeneous = isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (a +' b))
    first = S.smash ∘∙ (left-map ⋀→∙ id∙ S.Y)
    crossed = first ∘∙ (id∙ I.X ⋀→∙ right-map)
    module N₁ = Input.First.InDegree I.X S.X S.Y S.Z left-map S.smash homogeneous n j
    module N₂ = Input.Second.InDegree I.X I.Y S.Y S.Z right-map first homogeneous n j
    module N₃ = Output.At.InDegree I.X I.Y I.Z S.Z (Field.smash a b) target-map homogeneous n j

    comparison : crossed ≡ target-map ∘∙ Field.smash a b
    comparison = ⋀→∙Homogeneous≡ homogeneous
      (λ x y → funExt λ u → S.value (λ _ → x) (λ _ → y) u)

    image-product : (x : fst (πGr (suc n) I.X)) (y : fst (πGr (suc j) I.Y))
      → fst (πHom (suc I.P.degree) target-map) (I.P.product x y)
        ≡ P.product (fst (πHom (suc n) left-map) x) (fst (πHom (suc j) right-map) y)
    image-product x y = sym (N₃.product x y)
      ∙ cong (λ h → Pairing.At.product I.X I.Y S.Z h n j x y) (sym comparison)
      ∙ N₂.product x y ∙ N₁.product x (fst (πHom (suc j) right-map) y)

    left-coordinate : GroupIso (πGr (suc n) I.X) (AbGroup→Group ℤ/2)
    left-coordinate = compGroupIso (GroupEquiv→GroupIso (πIso (constant a) (suc n)))
      (compGroupIso (M.coefficientGroupIso (suc n) zero) unit-coordinate)

    right-coordinate : GroupIso (πGr (suc j) I.Y) (AbGroup→Group ℤ/2)
    right-coordinate = compGroupIso (GroupEquiv→GroupIso (πIso (constant b) (suc j)))
      (compGroupIso (GroupEquiv→GroupIso (πIso (cast-equivalence right-degree) (suc j)))
        (compGroupIso (M.coefficientGroupIso (suc j) zero) unit-coordinate))

    decoder : GroupHom (πGr (suc I.P.degree) I.Z) (AbGroup→Group ℤ/2)
    decoder = compGroupHom (πHom (suc I.P.degree) target-map)
      (compGroupHom C.decoder (GroupIso→GroupHom unit-coordinate))

    decoded-product : (x : fst (πGr (suc n) I.X)) (y : fst (πGr (suc j) I.Y))
      → fst decoder (I.P.product x y)
        ≡ Iso.fun (fst left-coordinate) x ·₂ Iso.fun (fst right-coordinate) y
    decoded-product x y =
      cong (λ z → Iso.fun (fst unit-coordinate) (fst C.decoder z)) (image-product x y)
      ∙ cong (Iso.fun (fst unit-coordinate))
        (C.product (fst (πHom (suc n) left-map) x) (fst (πHom (suc j) right-map) y))
      ∙ unit-cup (fst C.left-coordinate (fst (πHom (suc n) left-map) x))
          (fst C.right-coordinate (fst (πHom (suc j) right-map) y))

  opaque
    nonzero : I.NonzeroProduct
    nonzero x y nx ny p = Scalars.one-nonzero
      (sym (decoded-product x y
        ∙ cong₂ _·₂_ (nonzero-coordinate left-coordinate x nx) (nonzero-coordinate right-coordinate y ny))
       ∙ cong (fst decoder) p ∙ IsGroupHom.pres1 (snd decoder))

module Standard (n j : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc j)
    left-degree : Mapping.height k zero ≡ k
    left-degree = Mapping.height-sum k zero ∙ +-zero k
    right-degree : suc (Mapping.height (suc j) zero) ≡ l
    right-degree = cong suc (Mapping.height-sum (suc j) zero ∙ +-zero (suc j))

  opaque
    nonzero : InDegree.NonzeroProduct n j k l
    nonzero = subst2 (InDegree.NonzeroProduct n j) left-degree right-degree (NativeDegree.nonzero n j)
