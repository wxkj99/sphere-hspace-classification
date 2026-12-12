{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionContractibleRowFubini where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
  using (lUnit; rUnit; assoc; cong-∙; symDistr)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberCollapseNormalization as Collapse
import Hopf.StableRecognitionFiberPasting as Pasting

-- A full pointed square whose lower map has contractible domain.
-- The comparison below uses the EXACT collapse chosen by
-- PointedFiberSquare.ContractibleSource and constructs the resulting
-- nullhomotopy from the entire square.  In particular it does not
-- infer equality from a projection out of the output fiber.
module At {A B C D : Pointed₀}
  (f : A →∙ B) (g : C →∙ D)
  (upper : A →∙ C) (lower : B →∙ D)
  (face : g ∘∙ upper ≡ lower ∘∙ f)
  (contractible : isContr (typ C)) where

  module Contract = Square.ContractibleSource C D g contractible

  source : Square.PointedSquare A B C D
  Square.PointedSquare.top source = f
  Square.PointedSquare.bottom source = g
  Square.PointedSquare.left source = upper
  Square.PointedSquare.right source = lower
  Square.PointedSquare.commutes source = face

  constant : A →∙ D
  constant = (λ _ → pt D) , refl

  constant-compose : Contract.constant ∘∙ upper ≡ constant
  constant-compose = ΣPathP (refl , sym (rUnit refl))

  null : lower ∘∙ f ≡ constant
  null = (sym face ∙ cong (λ h → h ∘∙ upper) Contract.contracts)
    ∙ constant-compose

  U : Pointed₀
  U = Unit* , tt*

  to-unit : A →∙ U
  to-unit = (λ _ → tt*) , refl

  from-unit : U →∙ D
  from-unit = (λ _ → pt D) , refl

  null-face : from-unit ∘∙ to-unit ≡ lower ∘∙ f
  null-face = ΣPathP (refl , sym (rUnit refl)) ∙ sym null

  one-sided-square : Square.PointedSquare A B U D
  Square.PointedSquare.top one-sided-square = f
  Square.PointedSquare.bottom one-sided-square = from-unit
  Square.PointedSquare.left one-sided-square = to-unit
  Square.PointedSquare.right one-sided-square = lower
  Square.PointedSquare.commutes one-sided-square = null-face

  unit-collapse : fiber∙ from-unit →∙ Ω D
  unit-collapse = snd , refl

  original : fiber∙ f →∙ Ω D
  original = ≃∙map Contract.equivalence ∘∙ Square.On.row-map source

  one-sided : fiber∙ f →∙ Ω D
  one-sided = unit-collapse ∘∙ Square.On.row-map one-sided-square

  face-at : (a : typ A) → fst g (fst upper a) ≡ fst lower (fst f a)
  face-at a i = fst (face i) a

  contraction-at : (a : typ A) → fst g (fst upper a) ≡ pt D
  contraction-at a i = fst (Contract.contracts i) (fst upper a)

  null-value : (a : typ A)
    → (λ i → fst (null i) a) ≡ sym (face-at a) ∙ contraction-at a
  null-value a =
    cong-∙ (λ h → fst h a)
      (sym face ∙ cong (λ h → h ∘∙ upper) Contract.contracts)
      constant-compose
    ∙ cong (_∙ refl)
      (cong-∙ (λ h → fst h a) (sym face)
        (cong (λ h → h ∘∙ upper) Contract.contracts))
    ∙ sym (rUnit (sym (face-at a) ∙ contraction-at a))

  one-sided-value : (a : typ A) (p : fst f a ≡ pt B)
    → fst one-sided (a , p)
      ≡ sym (λ i → fst (null i) a) ∙ Pasting.action lower p
  one-sided-value a p = cong (_∙ Pasting.action lower p)
    (cong-∙ (λ h → fst h a)
      (ΣPathP (refl , sym (rUnit refl))) (sym null)
     ∙ sym (lUnit (λ i → fst (null (~ i)) a)))

  original-value : (a : typ A) (p : fst f a ≡ pt B)
    → fst original (a , p)
      ≡ sym (contraction-at a) ∙ (face-at a ∙ Pasting.action lower p)
  original-value a p = cong snd
    (Collapse.fiber-path-value g Contract.contracts
      (fst (Square.On.row-map source) (a , p)))

  -- This equality is in the whole loop space, including the path in
  -- D.  Homogeneity is used only to turn this full value equality into
  -- equality of the already pointed maps.
  value : (a : typ A) (p : fst f a ≡ pt B)
    → fst original (a , p) ≡ fst one-sided (a , p)
  value a p = original-value a p
    ∙ assoc (sym (contraction-at a)) (face-at a) (Pasting.action lower p)
    ∙ cong (_∙ Pasting.action lower p)
      (sym (symDistr (sym (face-at a)) (contraction-at a))
       ∙ cong sym (sym (null-value a)))
    ∙ sym (one-sided-value a p)

  comparison : original ≡ one-sided
  comparison = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ { (a , p) → value a p })
