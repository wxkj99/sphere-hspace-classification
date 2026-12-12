{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOneSidedRelativePairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; SmashAdjIso; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowConnect as Connect
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionFiberPasting as Pasting

-- An alternative relative construction with a proved connecting-input
-- formula.  It is NOT silently substituted for the earlier two-fiber
-- product.  Their mapping-fiber comparison remains a separate task.
-- The required high mapping space is contractible in the actual finite
-- Whitehead range; it gives a specified nullhomotopy without choice.
module At (A : Pointed₀) (B : Type) (f : typ A → B) (Y Z : Pointed₀)
  (low : (B , f (pt A)) ⋀∙ Y →∙ Z)
  (contractible : isContr (A ⋀∙ Y →∙ Z)) where

  B∙ : Pointed₀
  B∙ = B , f (pt A)

  arrow : A →∙ B∙
  arrow = f , refl

  H : Pointed₀
  H = Y →∙ Z ∙

  low-map : B∙ →∙ H
  low-map = Iso.fun SmashAdjIso low

  constant : A →∙ H
  constant = (λ _ → pt H) , refl

  high-contractible : isContr (A →∙ H)
  high-contractible = isOfHLevelRetractFromIso 0 (invIso SmashAdjIso) contractible

  null : low-map ∘∙ arrow ≡ constant
  null = isContr→isProp high-contractible _ _

  U∙ : Pointed₀
  U∙ = Unit* , tt*

  upper : A →∙ U∙
  upper = (λ _ → tt*) , refl

  bottom : U∙ →∙ H
  bottom = (λ _ → pt H) , refl

  face : bottom ∘∙ upper ≡ low-map ∘∙ arrow
  face = ΣPathP (refl , sym (rUnit refl)) ∙ sym null

  module C = Connect.At (typ A) B (typ U∙) (typ H) (pt A) (pt U∙)
    f (λ _ → pt H) upper low-map face

  collapse : fiber∙ bottom →∙ Ω H
  collapse = snd , refl

  curried : fiber∙ arrow →∙ (Y →∙ Ω Z ∙)
  curried = Mapping.At.step Y Z ∘∙ (collapse ∘∙ Square.On.row-map C.square)

  pairing : fiber∙ arrow ⋀∙ Y →∙ Ω Z
  pairing = Iso.inv SmashAdjIso curried

  opaque
    curried-connect : curried ∘∙ C.F.simple
      ≡ Mapping.At.step Y Z ∘∙ Ω→ low-map
    curried-connect = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
      (funExt λ p → cong (fst (Mapping.At.step Y Z)) (cong snd (C.value p)))

    adjoint-one : Mapping.Smash.adjoint B∙ Y Z low 1
      ≡ Mapping.At.step Y Z ∘∙ Ω→ low-map
    adjoint-one = First.adjoint-step B∙ Y Z low 0
      ∙ cong (λ h → Mapping.At.step Y Z ∘∙ Ω→ h) (∘∙-idʳ low-map)

    connect-input : pairing ∘∙ (C.F.simple ⋀→∙ idfun∙ Y)
      ≡ First.At.loop-first B∙ Y Z low
    connect-input = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p y →
      cong (λ h → fst (fst h p) y) (curried-connect ∙ sym adjoint-one)

  module WithNull (q : low-map ∘∙ arrow ≡ constant) where
    face-q : bottom ∘∙ upper ≡ low-map ∘∙ arrow
    face-q = ΣPathP (refl , sym (rUnit refl)) ∙ sym q

    module Q = Connect.At (typ A) B (typ U∙) (typ H) (pt A) (pt U∙)
      f (λ _ → pt H) upper low-map face-q

    curried-q : fiber∙ arrow →∙ (Y →∙ Ω Z ∙)
    curried-q = Mapping.At.step Y Z ∘∙ (collapse ∘∙ Square.On.row-map Q.square)

    pairing-q : fiber∙ arrow ⋀∙ Y →∙ Ω Z
    pairing-q = Iso.inv SmashAdjIso curried-q

    -- This is a full loop in Z, not a projection of a relative class.
    -- The nullhomotopy and the lower map's entire point path survive.
    value : (a : typ A) (p : f a ≡ f (pt A)) (y : typ Y)
      → fst pairing-q (inr ((a , p) , y))
        ≡ cong (λ h → fst h y)
          (sym (λ i → fst (q i) a) ∙ Pasting.action low-map p)
    value a p y = cong (cong (λ h → fst h y))
      (cong (_∙ Pasting.action low-map p)
        (cong-∙ (λ h → fst h a)
          (ΣPathP (refl , sym (rUnit refl))) (sym q)
         ∙ sym (lUnit (λ i → fst (q (~ i)) a))))

  from-null : (low-map ∘∙ arrow ≡ constant) → fiber∙ arrow ⋀∙ Y →∙ Ω Z
  from-null = WithNull.pairing-q

  null-normalization : (q : low-map ∘∙ arrow ≡ constant) → from-null q ≡ pairing
  null-normalization q = cong from-null
    (isProp→isSet (isContr→isProp high-contractible) _ _ q null)
