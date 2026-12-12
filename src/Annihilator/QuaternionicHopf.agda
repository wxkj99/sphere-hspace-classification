{-# OPTIONS --cubical --safe --guardedness --no-import-sorts --lossy-unification #-}

module Annihilator.QuaternionicHopf where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout
open import Cubical.HITs.Join
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)

open import Quaternion.Instance using (S³' ; µ)
open import Quaternion.Sphere using (S³'≃S³)
open import Geometry.QuaternionCoordinates using (leftEquiv ; rightEquiv)

open Iso

-- First stage of Cubical.Homotopy.Hopf, stopping before ua-lem.
-- Only invertible translations are needed: no units, connectedness,
-- associator, or unit/associator coherence is assumed here.
private
  retEq≡secEq : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B)
                  → (x : _) → secEq e (e .fst x) ≡ cong (e .fst) (retEq e x)
  retEq≡secEq {A = A} =
    EquivJ (λ B e → (x : _) → secEq e (e .fst x) ≡ cong (e .fst) (retEq e x))
           λ _ → refl

module FirstStage {ℓ : Level} {A : Type ℓ}
  (mul : A → A → A)
  (right-isEquiv : (x : A) → isEquiv (λ z → mul z x))
  (left-isEquiv : (x : A) → isEquiv (mul x)) where
  μ-eq : (x : A) → A ≃ A
  μ-eq x = (λ z → mul z x) , (right-isEquiv x)

  μ-eq' : (x : A) → A ≃ A
  μ-eq' x = mul x , left-isEquiv x

  Hopf : Susp (A) → Type ℓ
  Hopf north = A
  Hopf south = A
  Hopf (merid a i₁) = ua (μ-eq a) i₁

  TotalSpaceHopfPush : Type _
  TotalSpaceHopfPush =
    Pushout {A = A × A} fst λ x → mul (fst x) (snd x)

  TotalSpaceHopfPush→TotalSpace :
    TotalSpaceHopfPush → Σ[ x ∈ Susp (A) ] Hopf x
  TotalSpaceHopfPush→TotalSpace (inl x) = north , x
  TotalSpaceHopfPush→TotalSpace (inr x) = south , x
  TotalSpaceHopfPush→TotalSpace (push (x , y) i₁) =
    merid y i₁ , ua-gluePt (μ-eq y) i₁ x

  joinIso₁ : Iso (TotalSpaceHopfPush) (join (A) (A))
  joinIso₁ = theIso
    where
    F : TotalSpaceHopfPush → join (A) (A)
    F (inl x) = inl x
    F (inr x) = inr x
    F (push (a , x) i) = push a (mul a x) i

    G : join (A) (A) → TotalSpaceHopfPush
    G (inl x) = inl x
    G (inr x) = inr x
    G (push a b i) =
      (push (a , invEq (μ-eq' a) b) ∙ cong inr (secEq (μ-eq' a) b)) i

    s : section F G
    s (inl x) = refl
    s (inr x) = refl
    s (push a b i) j =
      hcomp (λ k → λ { (i = i0) → inl a
                      ; (i = i1) → inr (secEq (μ-eq' a) b (j ∨ k))
                      ; (j = i0) → F (compPath-filler
                                       (push (a , invEq (μ-eq' a) b))
                                       (cong inr (secEq (μ-eq' a) b)) k i)
                      ; (j = i1) → push a b i})
        (hcomp (λ k → λ { (i = i0) → inl a
                      ; (i = i1) → inr (secEq (μ-eq' a) b (~ k ∨ j))
                      ; (j = i0) → push a (secEq (μ-eq' a) b (~ k)) i
                      ; (j = i1) → push a b i})
               (push a b i))

    r : retract F G
    r (inl x) = refl
    r (inr x) = refl
    r (push (x , y) i) j =
      hcomp (λ k → λ { (i = i0) → inl x
                      ; (i = i1) → inr (mul x y)
                      ; (j = i0) → (push (x , invEq (μ-eq' x) (mul x y))
                                  ∙ (λ i₁ → inr (retEq≡secEq (μ-eq' x) y (~ k) i₁))) i
                      ; (j = i1) → push (x , y) i})
         (hcomp (λ k → λ { (i = i0) → inl x
                      ; (i = i1) → inr (mul x (retEq (μ-eq' x) y k))
                      ; (j = i1) → push (x , retEq (μ-eq' x) y k) i})
                ((push (x , invEq (μ-eq' x) (mul x y))) i))

    theIso : Iso TotalSpaceHopfPush (join (A) (A))
    fun theIso = F
    inv theIso = G
    sec theIso = s
    ret theIso = r

  -- Keep the explicit inverse, so the join projection is transparent.
  totalSpaceIso : Iso TotalSpaceHopfPush (Σ (Susp A) Hopf)
  totalSpaceIso = theIso
    where
    inv' : _ → _
    inv' (north , y) = inl y
    inv' (south , y) = inr y
    inv' (merid a i , y) =
      hcomp (λ k → λ { (i = i0) → push (y , a) (~ k)
                      ; (i = i1) → inr y})
            (inr (ua-unglue (μ-eq a) i y))
      where

      pp : PathP (λ i → ua (μ-eq a) i → TotalSpaceHopfPush)
                 inl inr
      pp = ua→ {e = μ-eq a} {B = λ _ → TotalSpaceHopfPush} λ b → push (b , a)

    sect : (x : _) → TotalSpaceHopfPush→TotalSpace (inv' x) ≡ x
    sect (north , x) = refl
    sect (south , x) = refl
    sect (merid a i , y) j =
      hcomp (λ k → λ { (i = i0) → merid a (~ k ∧ ~ j)
                                  , ua-gluePt (μ-eq a) (~ k ∧ ~ j) y
                      ; (i = i1) → south , y
                      ; (j = i0) →
                        TotalSpaceHopfPush→TotalSpace
                         (hfill (λ k → λ { (i = i0) → push (y , a) (~ k)
                                          ; (i = i1) → inr y})
                                (inS (inr (ua-unglue (μ-eq a) i y)))
                                k)
                      ; (j = i1) → merid a i , y})
            ((merid a (i ∨ ~ j)) , lem (μ-eq a) i j y)
      where
      lem : ∀ {ℓ} {A B : Type ℓ} (e : A ≃ B) →
                PathP (λ i → PathP (λ j → (y : ua e i) → ua e (i ∨ ~ j))
                 (λ y → ua-unglue e i y)
                 λ y → y)
                 (λ j y → ua-gluePt e (~ j) y)
                 refl
      lem {A = A} {B = B} =
        EquivJ (λ B e → PathP (λ i → PathP (λ j → (y : ua e i) → ua e (i ∨ ~ j))
          (λ y → ua-unglue e i y)
           λ y → y)
           (λ j y → ua-gluePt e (~ j) y)
           refl)
           λ i j a → ua-gluePt (idEquiv B) (i ∨ ~ j) (ua-unglue (idEquiv B) i a)

    retr : retract TotalSpaceHopfPush→TotalSpace inv'
    retr (inl x) = refl
    retr (inr x) = refl
    retr (push (x , y) i) j =
      hcomp (λ k → λ { (i = i0) → push (x , y) (~ k)
                      ; (i = i1) → inr (mul x y)
                      ; (j = i1) → push (x , y) (i ∨ ~ k)})
            (inr (mul x y))

    theIso : Iso TotalSpaceHopfPush (Σ (Susp (A)) Hopf)
    fun theIso = TotalSpaceHopfPush→TotalSpace
    inv theIso = inv'
    sec theIso = sect
    ret theIso = retr

  IsoTotalSpaceJoin : Iso (Σ[ x ∈ Susp (A) ] Hopf x) (join (A) (A))
  IsoTotalSpaceJoin =
    compIso (invIso totalSpaceIso)
            joinIso₁

  induced : TotalSpaceHopfPush → Susp A
  induced = fst ∘ TotalSpaceHopfPush→TotalSpace

  projection : join A A → Susp A
  projection = fst ∘ inv IsoTotalSpaceJoin

  -- In the stock join coordinates the meridian label is left division.
  projection-push : (a b : A)
    → cong projection (push a b) ≡ merid (invEq (μ-eq' a) b)
  projection-push a b =
    cong-∙ induced (push (a , invEq (μ-eq' a) b))
                   (cong inr (secEq (μ-eq' a) b))
    ∙ sym (rUnit (merid (invEq (μ-eq' a) b)))

-- Match the stock convention: μ-eq fixes the RIGHT argument, while
-- μ-eq' fixes the LEFT argument. Both forward functions are definitionally µ.
μ-eq : (x : S³') → S³' ≃ S³'
μ-eq x = rightEquiv x

μ-eq' : (x : S³') → S³' ≃ S³'
μ-eq' x = leftEquiv x

private
  module QHopf = FirstStage {A = S³'} µ
    (λ x → snd (μ-eq x)) (λ x → snd (μ-eq' x))

HopfFam : Susp S³' → Type
HopfFam = QHopf.Hopf

HopfFam-north : HopfFam north ≡ S³'
HopfFam-north = refl

HopfFam-south : HopfFam south ≡ S³'
HopfFam-south = refl

HopfFam-merid : (a : S³') → cong HopfFam (merid a) ≡ ua (rightEquiv a)
HopfFam-merid a = refl

totalJoin : Iso (Σ (Susp S³') HopfFam) (join S³' S³')
totalJoin = QHopf.IsoTotalSpaceJoin

private
  quaternionSphereIso : Iso S³' (S₊ 3)
  quaternionSphereIso = compIso (equivToIso S³'≃S³) IsoS³S3

totalS⁷ : Iso (Σ (Susp S³') HopfFam) (S₊ 7)
totalS⁷ = compIso totalJoin
  (compIso (Iso→joinIso quaternionSphereIso quaternionSphereIso)
           (IsoSphereJoin 3 3))

-- The actual projection of HopfFam in the stock totalJoin coordinates.
-- It is the Hopf construction on left division, not on the raw product.
hopfProj : join S³' S³' → Susp S³'
hopfProj = QHopf.projection

hopfProj-inl : (a : S³') → hopfProj (inl a) ≡ north
hopfProj-inl a = refl

hopfProj-inr : (b : S³') → hopfProj (inr b) ≡ south
hopfProj-inr b = refl

hopfProj-push : (a b : S³')
  → cong hopfProj (push a b) ≡ merid (invEq (leftEquiv a) b)
hopfProj-push = QHopf.projection-push

hopfProj-is-projection : (x : join S³' S³')
  → hopfProj x ≡ fst (inv totalJoin x)
hopfProj-is-projection x = refl
