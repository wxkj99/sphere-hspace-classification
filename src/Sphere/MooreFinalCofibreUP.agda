{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreFinalCofibreUP where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path
open import Cubical.Foundations.Transport
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base

-- The ordinary cone cocone, with its vertex fixed at the target basepoint.
CofibreCocone : {A B : Type₀} (f : A → B) (Y : Pointed₀) → Type₀
CofibreCocone {A} {B} f Y =
  Σ[ g ∈ (B → typ Y) ] ((a : A) → pt Y ≡ g (f a))

module _ {A B : Type₀} (f : A → B) (Y : Pointed₀) where
  private
    VertexCocone : Type₀
    VertexCocone = Σ[ v ∈ singl (pt Y) ]
      Σ[ g ∈ (B → typ Y) ] ((a : A) → fst v ≡ g (f a))

    vertexIso : Iso (cofib∙ f →∙ Y) VertexCocone
    Iso.fun vertexIso (g , p) =
      (g (inl tt) , sym p) , (g ∘ inr) , (λ a → cong g (push a))
    fst (Iso.inv vertexIso ((v , p) , g , h)) (inl tt) = v
    fst (Iso.inv vertexIso ((v , p) , g , h)) (inr b) = g b
    fst (Iso.inv vertexIso ((v , p) , g , h)) (push a i) = h a i
    snd (Iso.inv vertexIso ((v , p) , g , h)) = sym p
    Iso.sec vertexIso _ = refl
    Iso.ret vertexIso (g , p) = ΣPathP
      (funExt (λ { (inl tt) → refl ; (inr b) → refl ; (push a i) → refl })
      , refl)

  opaque
    cofibre-cocone-Iso : Iso (cofib∙ f →∙ Y) (CofibreCocone f Y)
    cofibre-cocone-Iso = compIso vertexIso
      (Σ-contractFstIso (isContrSingl (pt Y)))

-- Adding a pointed structure to a cocone, including the pointed coherence,
-- adds a contractible choice, not an extra nullhomotopy.
opaque
  cocone-pointing-isContr : {Y : Type₀} {z a b : Y}
    (p : z ≡ a) (r : a ≡ b)
    → isContr (Σ[ q ∈ (b ≡ z) ]
        PathP (λ i → p i ≡ z) refl (r ∙ q))
  cocone-pointing-isContr {z = z} p r =
    isOfHLevelRetractFromIso 0
      (Σ-cong-iso-fst (equivToIso (compPathlEquiv r)))
      (isContrSinglP (λ i → p i ≡ z) refl)

PointedCofibreCocone : {A B : Pointed₀} (f : A →∙ B)
  (Y : Pointed₀) → Type₀
PointedCofibreCocone {A} {B} f Y =
  Σ[ g ∈ (B →∙ Y) ] (const∙ A Y ≡ g ∘∙ f)

module _ {A B : Pointed₀} (f : A →∙ B) (Y : Pointed₀) where
  private
    PointedData : Type₀
    PointedData = Σ[ d ∈ CofibreCocone (fst f) Y ]
      Σ[ q ∈ (fst d (pt B) ≡ pt Y) ]
        PathP (λ i → snd d (pt A) i ≡ pt Y)
          refl (cong (fst d) (snd f) ∙ q)

    pointedDataIso : Iso (PointedCofibreCocone f Y) PointedData
    Iso.fun pointedDataIso ((g , q) , h) =
      (g , (λ a i → fst (h i) a)) , q , (λ i j → snd (h i) j)
    Iso.inv pointedDataIso ((g , h) , q , s) =
      (g , q) , (λ i → (λ a → h a i) , s i)
    Iso.sec pointedDataIso _ = refl
    Iso.ret pointedDataIso _ = refl

  opaque
    pointed-cocone-forget-Iso :
      Iso (PointedCofibreCocone f Y) (CofibreCocone (fst f) Y)
    pointed-cocone-forget-Iso = compIso pointedDataIso
      (equivToIso (Σ-contractSnd (λ d →
        cocone-pointing-isContr (snd d (pt A)) (cong (fst d) (snd f)))))

    cofibre-maps-Iso : Iso (cofib∙ (fst f) →∙ Y)
      (PointedCofibreCocone f Y)
    cofibre-maps-Iso = compIso (cofibre-cocone-Iso (fst f) Y)
      (invIso pointed-cocone-forget-Iso)

-- Transport a homotopy fibre along an equivalence of commuting arrows.
-- Both the square and the image of the chosen basepoint are retained.
opaque
  fibre-square-Iso : {A B C D : Type₀}
    (e : Iso A C) (d : Iso B D) (u : A → B) (v : C → D)
    (square : (a : A) → Iso.fun d (u a) ≡ v (Iso.fun e a))
    (b : B) (c : D) (base : Iso.fun d b ≡ c)
    → Iso (fiber u b) (fiber v c)
  fibre-square-Iso e d u v square b c base =
    Σ-cong-iso e (λ a → compIso (congIso d)
      (pathToIso (λ i → square a i ≡ base i)))
