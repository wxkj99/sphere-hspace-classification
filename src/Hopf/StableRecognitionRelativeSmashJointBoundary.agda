{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeSmashJointBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma using (ΣPathP; Σ-contractSnd)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionSmashFiberSource as Smash
import Hopf.StableRecognitionRelativeSmashSourceNormalization as Normalize
import Hopf.StableRecognitionSmashLeftFirst as First
import Hopf.StableRecognitionSmashLeftSecond as Second

-- A joint coordinate is essential: separate top/left path equalities
-- cannot be combined without identifying their vertex transport.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module N = Normalize.At A B X Y f g
  module S = N.S
  module EF = First.At S.F.F S.G.F Unit* X Y
    (λ _ → tt*) (λ _ → f (pt A)) (λ _ → g (pt B))
  module ES = Second.Codomain S.F.F S.G.F Unit* Unit* Y
    (λ _ → tt*) (λ _ → tt*) (λ _ → g (pt B))
  module RF = First.At S.F.F S.G.F (typ A) X Y fst f (λ y → g (fst y))
  module RS = Second.Domain A S.G.F (typ B) X Y f fst g

  unit-equivalence : typ (Joint.joint S.U.S.square) ≃ typ (S.F.F ⋀∙ S.G.F)
  unit-equivalence = Σ-contractSnd λ z → isContrΣ
    (isContr→isContrPath (Smash.smash-right-unit-contractible S.F.F) _ _)
    (λ _ → isContr→isContrPath (Smash.smash-left-unit-contractible S.G.F) _ _)

  unit-formula : (z : typ (S.F.F ⋀∙ S.G.F))
    → Joint.coordinate S.U.S.square (fst S.U.into-total-fiber z) ≡ invEq unit-equivalence z
  unit-formula z = sym (retEq unit-equivalence _)
    ∙ cong (invEq unit-equivalence) (S.U.into-vertex z)

  second-extension : typ (Joint.joint S.ExtendSecond.S.square)
    → typ (Joint.joint S.ExtendSecond.T.square)
  second-extension (a , p , q) = a ,
    snd (fst (Square.On.row-map S.ExtendSecond.top-square) (a , p)) , q

  first-extension : typ (Joint.joint S.ExtendFirst.H.square)
    → typ (Joint.joint S.ExtendFirst.C.square)
  first-extension (a , p , q) = a , p ,
    snd (fst (Square.On.row-map EF.extend-square) (a , q))

  first-restriction : typ (Joint.joint S.RestrictFirst.C.square)
    → typ (Joint.joint S.RestrictFirst.F.square)
  first-restriction (a , p , q) = fst S.RestrictFirst.H.bh a ,
    snd (fst (Square.On.row-map S.RestrictFirst.H.square) (a , p)) ,
    snd (fst (Square.On.row-map RF.restrict-square) (a , q))

  second-restriction : typ (Joint.joint S.RestrictSecond.S.square)
    → typ (Joint.joint S.RestrictSecond.T.square)
  second-restriction (a , p , q) = fst S.RestrictSecond.K.av a ,
    snd (fst (Square.On.row-map S.RestrictSecond.top-square) (a , p)) ,
    snd (fst (Square.On.row-map RS.left-square) (a , q))

  private
    es-natural : (face : N.SecondExtendFace) (z : typ (Square.On.total-fiber S.ExtendSecond.S.square))
      → Joint.coordinate S.ExtendSecond.T.square (fst (N.extend-second face) z)
        ≡ second-extension (Joint.coordinate S.ExtendSecond.S.square z)
    es-natural face ((a , p) , q) i = a ,
      snd (fst (Square.On.row-map S.ExtendSecond.top-square) (a , p)) ,
      snd (ES.left-formula face ((a , p) , q) i)

    ef-natural : (face : N.FirstExtendFace) (z : typ (Square.On.total-fiber S.ExtendFirst.H.square))
      → Joint.coordinate S.ExtendFirst.C.square (fst (N.extend-first face) z)
        ≡ first-extension (Joint.coordinate S.ExtendFirst.H.square z)
    ef-natural face ((a , p) , q) i = a , p , snd (EF.extend-left face ((a , p) , q) i)

    rf-natural : (face : N.FirstRestrictFace) (z : typ (Square.On.total-fiber S.RestrictFirst.C.square))
      → Joint.coordinate S.RestrictFirst.F.square (fst (N.restrict-first face) z)
        ≡ first-restriction (Joint.coordinate S.RestrictFirst.C.square z)
    rf-natural face ((a , p) , q) i = fst S.RestrictFirst.H.bh a ,
      snd (fst (Square.On.row-map S.RestrictFirst.H.square) (a , p)) ,
      snd (RF.restrict-left face ((a , p) , q) i)

    rs-natural : (face : N.SecondRestrictFace) (z : typ (Square.On.total-fiber S.RestrictSecond.S.square))
      → Joint.coordinate S.RestrictSecond.T.square (fst (N.restrict-second face) z)
        ≡ second-restriction (Joint.coordinate S.RestrictSecond.S.square z)
    rs-natural face ((a , p) , q) i = fst S.RestrictSecond.K.av a ,
      snd (fst (Square.On.row-map S.RestrictSecond.top-square) (a , p)) ,
      snd (RS.left-formula face ((a , p) , q) i)

  constant-stage : N.Faces → (S.F.F ⋀∙ S.G.F) →∙ Square.On.total-fiber S.Null.After.square
  constant-stage (e₁ , e₂ , r₁ , r₂) = N.extend-first e₁ ∘∙ (N.extend-second e₂ ∘∙ S.U.into-total-fiber)

  constant-value : typ (S.F.F ⋀∙ S.G.F) → typ (Joint.joint S.Null.After.square)
  constant-value z = first-extension (second-extension (invEq unit-equivalence z))

  constant-formula : (fs : N.Faces) (z : typ (S.F.F ⋀∙ S.G.F))
    → Joint.coordinate S.Null.After.square (fst (constant-stage fs) z) ≡ constant-value z
  constant-formula (e₁ , e₂ , r₁ , r₂) z =
    ef-natural e₁ (fst (N.extend-second e₂) (fst S.U.into-total-fiber z))
    ∙ cong first-extension (es-natural e₂ (fst S.U.into-total-fiber z))
    ∙ cong (λ w → first-extension (second-extension w)) (unit-formula z)

  null-equivalence : Joint.joint S.Null.Before.square ≃∙ Joint.joint S.Null.After.square
  null-equivalence = Square.pointed-path-equivalence (cong Joint.joint S.Null.squares)

  null-stage : N.Faces → (S.F.F ⋀∙ S.G.F) →∙ Square.On.total-fiber S.Null.Before.square
  null-stage fs = ≃∙map (invEquiv∙ S.Null.total-fibers) ∘∙ constant-stage fs

  null-value : typ (S.F.F ⋀∙ S.G.F) → typ (Joint.joint S.Null.Before.square)
  null-value z = invEq (fst null-equivalence) (constant-value z)

  null-formula : (fs : N.Faces) (z : typ (S.F.F ⋀∙ S.G.F))
    → Joint.coordinate S.Null.Before.square (fst (null-stage fs) z) ≡ null-value z
  null-formula fs z = cong
      (λ e → Joint.coordinate S.Null.Before.square (invEq (fst e) (fst (constant-stage fs) z)))
      S.Null.total-fibers-definition
    ∙ Joint.joint-inverse-path S.Null.Before.square S.Null.squares (fst (constant-stage fs) z)
    ∙ cong (invEq (fst null-equivalence)) (constant-formula fs z)

  value : typ (S.F.F ⋀∙ S.G.F) → typ (Joint.joint S.Q.square)
  value z = second-restriction (first-restriction (null-value z))

  normalized-formula : (fs : N.Faces) (z : typ (S.F.F ⋀∙ S.G.F))
    → Joint.coordinate S.Q.square (fst (N.normalized-source fs) z) ≡ value z
  normalized-formula fs@(e₁ , e₂ , r₁ , r₂) z =
    rs-natural r₂ (fst (N.restrict-first r₁) (fst (null-stage fs) z))
    ∙ cong second-restriction (rf-natural r₁ (fst (null-stage fs) z))
    ∙ cong (λ w → second-restriction (first-restriction w)) (null-formula fs z)

  formula : (fs : N.Faces) (z : typ (S.F.F ⋀∙ S.G.F))
    → Joint.coordinate S.Q.square (fst S.map z) ≡ value z
  formula fs z = cong (λ h → Joint.coordinate S.Q.square (fst h z)) (N.normalization fs)
    ∙ normalized-formula fs z

  constant-generator : (x : typ S.F.F) (y : typ S.G.F)
    → constant-value (inr (x , y))
      ≡ (inr (x , y) , sym (push (inl x)) , sym (push (inr y)))
  constant-generator x y = cong (λ w → first-extension (second-extension w))
      (retEq unit-equivalence (inr (x , y) , sym (push (inl x)) , sym (push (inr y))))
    ∙ ΣPathP (refl , λ i →
      (sym (lUnit (sym (push (inl x)) ∙ refl)) ∙ sym (rUnit (sym (push (inl x))))) i ,
      (sym (lUnit (sym (push (inr y)) ∙ refl)) ∙ sym (rUnit (sym (push (inr y))))) i)

  null-generator : (x : typ S.F.F) (y : typ S.G.F)
    → null-value (inr (x , y))
      ≡ (inr (x , y) ,
        cong (λ v → inr (x , v)) (snd y) ∙ sym (push (inl x)) ,
        cong (λ v → inr (v , y)) (snd x) ∙ sym (push (inr y)))
  null-generator x y = cong (invEq (fst null-equivalence)) (constant-generator x y)
    ∙ Joint.maps-inverse-value (S.Null.Before.av , S.Null.Before.bh)
      (λ i → S.Null.squares i .Square.PointedSquare.top , S.Null.squares i .Square.PointedSquare.left)
      (inr (x , y) , sym (push (inl x)) , sym (push (inr y)))

  standard-generator : (x : typ S.F.F) (y : typ S.G.F) → typ (Joint.joint S.Q.square)
  standard-generator x y = inr (fst x , fst y) ,
    cong (λ v → inr (fst x , v)) (snd y) ∙ sym (push (inl (fst x))) ,
    cong (λ v → inr (v , fst y)) (snd x) ∙ sym (push (inr (fst y)))

  private
    restrict-generator : (x : typ S.F.F) (y : typ S.G.F)
      → second-restriction (first-restriction
          (inr (x , y) ,
            cong (λ v → inr (x , v)) (snd y) ∙ sym (push (inl x)) ,
            cong (λ v → inr (v , y)) (snd x) ∙ sym (push (inr y))))
        ≡ standard-generator x y
    restrict-generator x y = ΣPathP (refl , λ i → p-normal i , q-normal i)
      where
      p-normal = sym (lUnit _) ∙ sym (rUnit _)
        ∙ sym (lUnit _) ∙ sym (rUnit _)
        ∙ cong-∙ (fst S.RestrictFirst.H.α)
          (cong (λ v → inr (x , v)) (snd y)) (sym (push (inl x)))
      q-normal = sym (lUnit _) ∙ sym (rUnit _)
        ∙ cong (cong (fst RS.P.K.β)) (sym (lUnit _) ∙ sym (rUnit _))
        ∙ cong-∙ (fst RS.P.K.β)
          (cong (λ v → inr (v , y)) (snd x)) (sym (push (inr y)))

  value-generator : (x : typ S.F.F) (y : typ S.G.F)
    → value (inr (x , y)) ≡ standard-generator x y
  value-generator x y =
    cong (λ w → second-restriction (first-restriction w)) (null-generator x y)
    ∙ restrict-generator x y

  generator : (fs : N.Faces) (x : typ S.F.F) (y : typ S.G.F)
    → Joint.coordinate S.Q.square (fst S.map (inr (x , y))) ≡ standard-generator x y
  generator fs x y = formula fs (inr (x , y))
    ∙ value-generator x y
