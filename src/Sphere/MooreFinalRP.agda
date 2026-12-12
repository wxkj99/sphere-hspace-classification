{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreFinalRP where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.S1 using (S¹; base; loop; IsoFunSpaceS¹)
open import Cubical.HITs.Pushout using (inl; inr; push)
open import Cubical.HITs.RPn using (RP²; point; line; square; RP²FunCharacIso)
open import Sphere.MooreSqSuspension using (P; P∙; sphere-double)
open import Sphere.MooreSqGeometryBase
  using (circle-RP²; circle-double-action; RP²-double-null; RP²-cone; P→RP²; P→RP²∙)
open import Sphere.MooreFinalRPCells
open import Sphere.MooreFinalRPNaturality using (RP-null-natural)

RP²∙ : Pointed₀
RP²∙ = RP² , point

private
  double : S¹ → S¹
  double = fst (sphere-double 0)

  circle-rec : {Z : Type₀} (x : Z) → x ≡ x → S¹ → Z
  circle-rec x p = Iso.inv IsoFunSpaceS¹ (x , p)

PData : Type₀ → Type₀
PData Z = Σ[ x ∈ Z ] Σ[ p ∈ (x ≡ x) ]
  cong (circle-rec x p ∘ double) loop ≡ refl

P-data-Iso : (Z : Type₀) → Iso (PData Z) (P → Z)
P-data-Iso Z = compIso (invIso Σ-assoc-Iso)
  (compIso (Σ-cong-iso-fst (invIso IsoFunSpaceS¹))
    (compIso (NormalizedCofibre.raw-Iso double Z)
      (invIso (CofibreCells.maps-Iso double refl Z))))

negative-cell : {Z : Type₀} (x : Z) (p : x ≡ x)
  → p ≡ sym p
  → cong (circle-rec x (sym p) ∘ double) loop ≡ refl
negative-cell x p s = circle-double-action (circle-rec x (sym p))
  ∙ cong (sym p ∙_) (sym s) ∙ rCancel (sym p)

opaque
  negative-cell-isEquiv : {Z : Type₀} (x : Z) (p : x ≡ x)
    → isEquiv (negative-cell x p)
  negative-cell-isEquiv x p = snd
    (compEquiv (isoToEquiv symIso)
      (compEquiv (congEquiv (compPathlEquiv (sym p)))
        (compEquiv (compPathrEquiv (rCancel (sym p)))
          (compPathlEquiv (circle-double-action (circle-rec x (sym p)))))))

RP-P-data-equiv : (Z : Type₀) → RPData Z ≃ PData Z
RP-P-data-equiv Z = Σ-cong-equiv-snd λ x →
  Σ-cong-equiv (isoToEquiv symIso) λ p →
    negative-cell x p , negative-cell-isEquiv x p

-- A cellular equivalence; identifying its map with precomposition is a
-- separate obligation, since the orientation and the 2-cell matter.
RP-cells-P-maps-equiv : (Z : Type₀) → RPData Z ≃ (P → Z)
RP-cells-P-maps-equiv Z = compEquiv (RP-P-data-equiv Z) (isoToEquiv (P-data-Iso Z))

opaque
  unfolding circle-double-action
  rec-null-naturality : {Z : Type₀} (a : RPData Z)
    → cong (cong (RP-rec a)) RP²-double-null
      ≡ negative-cell (fst a) (fst (snd a)) (snd (snd a))
  rec-null-naturality a = RP-null-natural (RP-rec a)

private
  normalized-maps-Iso : (Z : Type₀)
    → Iso (NormalizedCofibre.Data double Z) (P → Z)
  normalized-maps-Iso Z = compIso (NormalizedCofibre.raw-Iso double Z)
    (invIso (CofibreCells.maps-Iso double refl Z))

opaque
  -- The circle eta path is retained here.  Declaring it constant on all
  -- points would lose its coherence at double(loop).
  normalized-cell-naturality : {Z : Type₀} (a : RPData Z)
    → Path (NormalizedCofibre.Data double Z)
        (circle-rec (fst a) (sym (fst (snd a))) ,
          negative-cell (fst a) (fst (snd a)) (snd (snd a)))
        (RP-rec a ∘ circle-RP² , cong (cong (RP-rec a)) RP²-double-null)
  normalized-cell-naturality a = ΣPathP
    (circle-eta , ((λ k → circle-double-action (circle-eta k)
      ∙ cong (sym (fst (snd a)) ∙_) (sym (snd (snd a)))
      ∙ rCancel (sym (fst (snd a)))) ▷ sym (RP-null-natural (RP-rec a))))
    where
    circle-eta : circle-rec (fst a) (sym (fst (snd a)))
      ≡ RP-rec a ∘ circle-RP²
    circle-eta = Iso.ret IsoFunSpaceS¹ (RP-rec a ∘ circle-RP²)

  normalized-actual-map : {Z : Type₀} (f : RP² → Z)
    → Iso.fun (normalized-maps-Iso Z)
        (f ∘ circle-RP² , cong (cong f) RP²-double-null)
      ≡ f ∘ P→RP²
  normalized-actual-map {Z = Z} f =
    cong (Iso.inv (CofibreCells.maps-Iso double refl Z))
      (ΣPathP (refl , ΣPathP (refl , cone-eta)))
    ∙ Iso.ret (CofibreCells.maps-Iso double refl Z) (f ∘ P→RP²)
    where
    cone-eta : Iso.inv
        (circle-sections-Iso (λ a → f point ≡ f (circle-RP² (double a))))
        (refl , (λ i j → f (RP²-double-null (~ j) i)))
      ≡ (λ a → cong f (RP²-cone a))
    cone-eta = Iso.ret
      (circle-sections-Iso (λ a → f point ≡ f (circle-RP² (double a))))
      (λ a → cong f (RP²-cone a))

  cellular-map-is-precomposition : {Z : Type₀} (a : RPData Z)
    → fst (RP-cells-P-maps-equiv Z) a ≡ RP-rec a ∘ P→RP²
  cellular-map-is-precomposition {Z = Z} a =
    cong (Iso.fun (normalized-maps-Iso Z)) (normalized-cell-naturality a)
    ∙ normalized-actual-map (RP-rec a)

  RP-unpointed-maps-isEquiv : (Z : Type₀)
    → isEquiv (λ (g : RP² → Z) → g ∘ P→RP²)
  RP-unpointed-maps-isEquiv Z =
    rCancelIsEquiv (λ (g : RP² → Z) → g ∘ P→RP²) RP-rec
      (subst isEquiv (funExt cellular-map-is-precomposition)
        (snd (RP-cells-P-maps-equiv Z)))
      (isoToIsEquiv (invIso RP²FunCharacIso))

  RP-maps-isEquiv : (Z : Pointed₀)
    → isEquiv (λ (g : RP²∙ →∙ Z) → g ∘∙ P→RP²∙)
  RP-maps-isEquiv Z = subst isEquiv
    (funExt λ g → ΣPathP (refl , lUnit (snd g))) (snd pointed-equiv)
    where
    pointed-equiv : (RP²∙ →∙ Z) ≃ (P∙ →∙ Z)
    pointed-equiv = Σ-cong-equiv-fst
      {B = λ (h : P → typ Z) → h (inl tt) ≡ pt Z}
      ((λ (g : RP² → typ Z) → g ∘ P→RP²) , RP-unpointed-maps-isEquiv (typ Z))
