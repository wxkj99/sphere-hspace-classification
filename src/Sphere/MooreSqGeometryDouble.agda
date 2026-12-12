{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqGeometryDouble where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.SmashProduct
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→pres∙)
open import Sphere.MooreSqSuspension using (sphere-double; suspension-double; K-suspension-double)
open import Sphere.MooreSqGeometryBase using (circle-double-action)

module SuspensionSmashDouble (X : Pointed₀) where
  private
    B : Pointed₀
    B = Bool , true

    C : Pointed₀
    C = S¹ , base

  -- The unlifted form of the library's smash unit (⋀lIdIso).
  unit-map : B ⋀ X → typ X
  unit-map (inl tt) = pt X
  unit-map (inr (false , x)) = x
  unit-map (inr (true , x)) = pt X
  unit-map (push (inl false) i) = pt X
  unit-map (push (inl true) i) = pt X
  unit-map (push (inr x) i) = pt X
  unit-map (push (push tt j) i) = pt X

  unit-Iso : Iso (B ⋀ X) (typ X)
  Iso.fun unit-Iso = unit-map
  Iso.inv unit-Iso x = inr (false , x)
  Iso.sec unit-Iso x = refl
  Iso.ret unit-Iso = ⋀-fun≡ _ _ (sym (push (inl false))) h hₗ
    (λ x → compPath-filler (sym (push (inl false))) (push (inr x)))
    where
    h : (bx : Bool × typ X) → inr (false , unit-map (inr bx)) ≡ inr bx
    h (false , x) = refl
    h (true , x) = sym (push (inl false)) ∙ push (inr x)
    unit-coherence : Path (Path (B ⋀ X) (inl tt) (inr (true , pt X)))
      (push (inl true)) (push (inr (pt X)))
    unit-coherence i j = push (push tt i) j
    hₗ : (b : Bool)
      → PathP (λ i → inr (false , unit-map (push (inl b) i)) ≡ push (inl b) i)
          (sym (push (inl false))) (h (b , pt X))
    hₗ false i j = push (inl false) (i ∨ ~ j)
    hₗ true = compPath-filler (sym (push (inl false))) (push (inl true))
      ▷ cong (sym (push (inl false)) ∙_) unit-coherence

  private
    circle-back : Susp∙ Bool ≃∙ C
    circle-back = isoToEquiv (invIso S¹IsoSuspBool) , refl

    G : Susp∙ Bool ⋀ X → C ⋀ X
    G = (SuspBool→S¹ , refl) ⋀→ idfun∙ X

  suspension-smash : Susp∙ (typ X) ≃∙ (C ⋀∙ X)
  suspension-smash =
    compEquiv∙ (isoToEquiv (congSuspIso (invIso unit-Iso)) , refl)
      (compEquiv∙ (isoToEquiv (invIso SuspSmashCommIso) , refl)
        (⋀≃ circle-back (idEquiv∙ X) , refl))

  to-smash : Susp (typ X) → C ⋀ X
  to-smash = fst (fst suspension-smash)

  private
    Y : Pointed₀
    Y = C ⋀∙ X

    p : (x : typ X) → Path (typ Y) (pt Y) (inr (base , x))
    p x = push (inr x) ∙ refl

    circle-at : (x : typ X) → C →∙ Y
    circle-at x = (λ a → inr (a , x)) , sym (p x)

    L : (x : typ X) → typ (Ω Y)
    L x = fst (Ω→ (circle-at x)) loop

    D : typ Y → typ Y
    D = sphere-double 0 ⋀→ idfun∙ X

  opaque
    to-smash-meridian : (x : typ X) → cong to-smash (merid x) ≡ L x
    to-smash-meridian x = cong-∙∙ G (push (inr x))
      (λ i → inr (toSusp B false i , x)) (sym (push (inr x)))
      ∙ cong (λ q → p x ∙∙ q ∙∙ sym (p x))
          (λ j i → inr (S¹→SuspBool→S¹ (loop i) j , x))

    circle-at-base-null : circle-at (pt X) ≡ const∙ C Y
    circle-at-base-null =
      (λ i → ((λ a → inr (a , pt X))) , sym (p-correction i))
      ∙ sym contraction
      where
      p-correction : p (pt X) ≡ push (inl base)
      p-correction = sym (rUnit (push (inr (pt X))))
        ∙ (λ i → push (push tt (~ i)))
      contraction : const∙ C Y
        ≡ ((λ a → inr (a , pt X)) , sym (push (inl base)))
      fst (contraction i) a = push (inl a) i
      snd (contraction i) j = push (inl base) (i ∧ ~ j)

    base-meridian-null : cong to-smash (merid (pt X)) ≡ refl
    base-meridian-null = to-smash-meridian (pt X)
      ∙ cong (λ f → fst (Ω→ f) loop) circle-at-base-null
      ∙ sym (rUnit refl)

    meridian-loop-action : (x : typ X)
      → cong to-smash (toSusp X x) ≡ L x
    meridian-loop-action x =
      cong-∙ to-smash (merid x) (sym (merid (pt X)))
      ∙ cong₂ _∙_ (to-smash-meridian x) (cong sym base-meridian-null)
      ∙ sym (rUnit (L x))

    doubled-p : (x : typ X) → cong D (p x) ≡ p x
    doubled-p x = cong-∙ D (push (inr x)) refl
      ∙ sym (rUnit (p x))

    doubled-L : (x : typ X) → cong D (L x) ≡ L x ∙ L x
    doubled-L x =
      cong-∙∙ D (p x) (λ i → inr (loop i , x)) (sym (p x))
      ∙ (λ i → doubled-p x i
           ∙∙ circle-double-action (λ a → inr (a , x)) i
           ∙∙ sym (doubled-p x i))
      ∙ cong (λ q → p x ∙∙ q ∙∙ sym (p x))
          (sym (cong-∙ (λ a → inr (a , x)) loop loop))
      ∙ Ω→pres∙ (circle-at x) loop loop

    coH-double-action : (x : typ X)
      → cong (to-smash ∘ fst (suspension-double X)) (merid x)
        ≡ L x ∙ L x
    coH-double-action x =
      cong-∙ to-smash
        (fst (Ω→ (idfun∙ (Susp∙ (typ X)))) (toSusp X x))
        (fst (Ω→ (idfun∙ (Susp∙ (typ X)))) (toSusp X x))
      ∙ cong₂ _∙_ normalized normalized
      where
      normalized : cong to-smash
          (fst (Ω→ (idfun∙ (Susp∙ (typ X)))) (toSusp X x)) ≡ L x
      normalized = cong (cong to-smash) (sym (rUnit (toSusp X x)))
        ∙ meridian-loop-action x

    double-commutes : to-smash ∘ fst (suspension-double X) ≡ D ∘ to-smash
    double-commutes i north = inl tt
    double-commutes i south = inl tt
    double-commutes i (merid x j) =
      (coH-double-action x
       ∙ sym (cong (cong D) (to-smash-meridian x) ∙ doubled-L x)) i j

    double-cofibre-smash : cofib∙ (fst (suspension-double X))
      ≃∙ cofib∙ (sphere-double 0 ⋀→ idfun∙ X)
    double-cofibre-smash =
      isoToEquiv (pushoutIso (λ _ → tt) (fst (suspension-double X))
        (λ _ → tt) D
        (fst suspension-smash) (idEquiv Unit) (fst suspension-smash)
        refl double-commutes) , refl
