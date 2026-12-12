{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreFinalCofibreCanonical where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (second-in-isEquiv-comp→isEquiv)
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.SmashProduct.Base
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Sphere.MooreSqGeometryBase using
  (cofibre-inclusion∙; cofibre-inclusion-null; smash-cofibre-null; smash-constant-left;
   cofibre-smash-comparison∙)
open import Sphere.MooreFinalCofibreUP
open import Sphere.MooreFinalCofibreAdj

cofibre-rec∙ : {A B Y : Pointed₀} (f : A →∙ B)
  (d : PointedCofibreCocone f Y) → cofib∙ (fst f) →∙ Y
fst (cofibre-rec∙ {Y = Y} f (g , n)) (inl tt) = pt Y
fst (cofibre-rec∙ f (g , n)) (inr b) = fst g b
fst (cofibre-rec∙ f (g , n)) (push a i) = fst (n i) a
snd (cofibre-rec∙ f d) = refl

opaque
  unfolding cofibre-maps-Iso cofibre-cocone-Iso pointed-cocone-forget-Iso

  cofibre-rec-is-inverse : {A B Y : Pointed₀} (f : A →∙ B)
    (d : PointedCofibreCocone f Y)
    → cofibre-rec∙ f d ≡ Iso.inv (cofibre-maps-Iso f Y) d
  cofibre-rec-is-inverse f (g , n) = ΣPathP
    (funExt (λ { (inl tt) → refl ; (inr b) → refl ; (push a i) → refl })
    , refl)

opaque
  triangle-pointing : {T : Type₀} {z a b : T}
    (p : z ≡ a) (r : a ≡ b) (q : b ≡ z)
    → Square refl (r ∙ q) p refl → sym (p ∙ r) ≡ q
  triangle-pointing p r q s =
    rUnit (sym (p ∙ r))
    ∙ cong (sym (p ∙ r) ∙_) (sym cancellation)
    ∙ compPathl-cancel (sym (p ∙ r)) q
    where
    cancellation : (p ∙ r) ∙ q ≡ refl
    cancellation = sym (assoc p r q) ∙ Square→compPath s ∙ sym (rUnit refl)

  cofibre-rec-inclusion : {A B Y : Pointed₀} (f : A →∙ B)
    (d : PointedCofibreCocone f Y)
    → cofibre-rec∙ f d ∘∙ cofibre-inclusion∙ f ≡ fst d
  cofibre-rec-inclusion {A} {B} {Y} f (g , n) = ΣPathP (refl , point)
    where
    R : cofib (fst f) → typ Y
    R = fst (cofibre-rec∙ f (g , n))
    point : snd (cofibre-rec∙ f (g , n) ∘∙ cofibre-inclusion∙ f) ≡ snd g
    point = sym (rUnit (cong R (snd (cofibre-inclusion∙ f))))
      ∙ cong sym (cong-∙ R (push (pt A)) (cong inr (snd f)))
      ∙ triangle-pointing (λ i → fst (n i) (pt A))
          (cong (fst g) (snd f)) (snd g) (λ i j → snd (n i) j)

  cofibre-rec-inclusion-β : {A B Y : Pointed₀} (f : A →∙ B)
    (d : PointedCofibreCocone f Y)
    → cong fst (cofibre-rec-inclusion f d) ≡ refl
  cofibre-rec-inclusion-β f d = refl

-- Strict postcomposition keeps a reflexive basepoint proof reflexive.
strict-post : {A Y : Pointed₀} {Z : Type₀} (k : typ Y → Z)
  → A →∙ Y → A →∙ (Z , k (pt Y))
strict-post k g = (k ∘ fst g) , cong k (snd g)

opaque
  strict-post-comp : {A B Y : Pointed₀} {Z : Type₀}
    (k : typ Y → Z) (g : B →∙ Y) (f : A →∙ B)
    → strict-post k (g ∘∙ f) ≡ strict-post k g ∘∙ f
  strict-post-comp k g f = ΣPathP
    (refl , cong-∙ k (cong (fst g) (snd f)) (snd g))

  strict-post-comp-β : {A B Y : Pointed₀} {Z : Type₀}
    (k : typ Y → Z) (g : B →∙ Y) (f : A →∙ B)
    → cong fst (strict-post-comp k g f) ≡ refl
  strict-post-comp-β k g f = refl

strict-post-cocone : {A B Y : Pointed₀} {Z : Type₀}
  (f : A →∙ B) (k : typ Y → Z)
  → PointedCofibreCocone f Y → PointedCofibreCocone f (Z , k (pt Y))
strict-post-cocone f k (g , n) = strict-post k g ,
  cong (strict-post k) n ∙ strict-post-comp k g f

opaque
  strict-post-cocone-β : {A B Y : Pointed₀} {Z : Type₀}
    (f : A →∙ B) (k : typ Y → Z) (d : PointedCofibreCocone f Y)
    (a : typ A)
    → cong (λ s → fst s a) (snd (strict-post-cocone f k d))
      ≡ cong (λ s → k (fst s a)) (snd d)
  strict-post-cocone-β f k (g , n) a =
    cong-∙ (λ s → fst s a) (cong (strict-post k) n) (strict-post-comp k g f)
    ∙ cong (cong (λ s → k (fst s a)) n ∙_)
        (cong (λ p → cong (λ h → h a) p) (strict-post-comp-β k g f))
    ∙ sym (rUnit (cong (λ s → k (fst s a)) n))

  cofibre-rec-strict-post : {A B Y : Pointed₀} {Z : Type₀}
    (f : A →∙ B) (k : typ Y → Z) (d : PointedCofibreCocone f Y)
    → cofibre-rec∙ f (strict-post-cocone f k d)
      ≡ strict-post k (cofibre-rec∙ f d)
  cofibre-rec-strict-post f k d = ΣPathP
    (funExt (λ { (inl tt) → refl ; (inr b) → refl
      ; (push a i) → λ j → strict-post-cocone-β f k d a j i }) , refl)

  cofibre-rec-isEquiv : {A B Y : Pointed₀} (f : A →∙ B)
    → isEquiv (cofibre-rec∙ {Y = Y} f)
  cofibre-rec-isEquiv {Y = Y} f = subst isEquiv
    (sym (funExt (cofibre-rec-is-inverse f)))
    (isoToIsEquiv (invIso (cofibre-maps-Iso f Y)))

-- Unlike an arbitrary isomorphism of the fibres, this presentation has an
-- explicit forward action on the entire nullhomotopy.
smash-cocone : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
  → PointedCofibreCocone f (X →∙ Y ∙)
  → PointedCofibreCocone (f ⋀→∙ idfun∙ X) Y
smash-cocone {A} f X Y (g , n) = Iso.inv SmashAdjIso g ,
  sym (smash-uncurry-constant A X Y)
    ∙ (cong (Iso.inv SmashAdjIso) n ∙ smash-uncurry-precompose f g)

opaque
  smash-cocone-isEquiv : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    → isEquiv (smash-cocone f X Y)
  smash-cocone-isEquiv {A} f X Y = isoToIsEquiv
    (Σ-cong-iso (invIso SmashAdjIso) (λ g →
      compIso (congIso (invIso SmashAdjIso))
        (compIso (equivToIso (compPathrEquiv (smash-uncurry-precompose f g)))
          (equivToIso (compPathlEquiv (sym (smash-uncurry-constant A X Y)))))))

  smash-cocone-β : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    (d : PointedCofibreCocone f (X →∙ Y ∙)) (a : typ A) (x : typ X)
    → cong (λ s → fst s (inr (a , x))) (snd (smash-cocone f X Y d))
      ≡ cong (λ s → fst (fst s a) x) (snd d)
  smash-cocone-β {A} f X Y (g , n) a x =
    cong-∙ ev (sym (smash-uncurry-constant A X Y))
      (cong (Iso.inv SmashAdjIso) n ∙ smash-uncurry-precompose f g)
    ∙ cong₂ _∙_ (cong sym (smash-uncurry-constant-β A X Y a x))
        (cong-∙ ev (cong (Iso.inv SmashAdjIso) n) (smash-uncurry-precompose f g)
        ∙ cong (cong (λ s → fst (fst s a) x) n ∙_)
            (smash-uncurry-precompose-β f g a x)
        ∙ sym (rUnit (cong (λ s → fst (fst s a) x) n)))
    ∙ sym (lUnit (cong (λ s → fst (fst s a) x) n))
    where
    ev : (A ⋀∙ X) →∙ Y → typ Y
    ev s = fst s (inr (a , x))

opaque
  -- A path between cocones retains the full attaching homotopy.  For a
  -- homogeneous target its remaining equality is detected on smash pairs.
  smash-cocone-path : {A B X Y : Pointed₀} (hom : isHomogeneous Y)
    (f : A →∙ B)
    (d e : PointedCofibreCocone (f ⋀→∙ idfun∙ X) Y)
    (q : fst d ≡ fst e)
    → ((a : typ A) (x : typ X)
      → cong (λ s → fst s (inr (a , x)))
          (snd d ∙ cong (_∘∙ (f ⋀→∙ idfun∙ X)) q)
        ≡ cong (λ s → fst s (inr (a , x))) (snd e))
    → d ≡ e
  smash-cocone-path {X = X} hom f d e q r = ΣPathP
    (q , compPath→Square
      (sym (lUnit (snd e)) ∙ sym
        (smash-homogeneous-path-ext hom
          (snd d ∙ cong (_∘∙ (f ⋀→∙ idfun∙ X)) q) (snd e) r)))

  strict-post-to-compose : {A Y : Pointed₀} {Z : Type₀}
    (k : typ Y → Z) (g : A →∙ Y)
    → strict-post k g ≡ (k , refl) ∘∙ g
  strict-post-to-compose k g = ΣPathP (refl , rUnit (cong k (snd g)))

  strict-post-to-compose-β : {A Y : Pointed₀} {Z : Type₀}
    (k : typ Y → Z) (g : A →∙ Y)
    → cong fst (strict-post-to-compose k g) ≡ refl
  strict-post-to-compose-β k g = refl

normalized-smash-map : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
  → PointedCofibreCocone f (X →∙ Y ∙) → (cofib∙ (fst f) ⋀∙ X) →∙ Y
normalized-smash-map f X Y d = Iso.inv SmashAdjIso (cofibre-rec∙ f d)

canonical-smash-cocone : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
  → PointedCofibreCocone (f ⋀→∙ idfun∙ X) (cofib∙ (fst f) ⋀∙ X)
canonical-smash-cocone f X =
  (cofibre-inclusion∙ f ⋀→∙ idfun∙ X) , smash-cofibre-null f X

post-canonical-cocone : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
  → PointedCofibreCocone f (X →∙ Y ∙)
  → PointedCofibreCocone (f ⋀→∙ idfun∙ X) Y
post-canonical-cocone f X Y d = strict-post-cocone (f ⋀→∙ idfun∙ X)
  (fst (normalized-smash-map f X Y d)) (canonical-smash-cocone f X)

opaque
  normalized-cocone-base : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    (d : PointedCofibreCocone f (X →∙ Y ∙))
    → fst (post-canonical-cocone f X Y d) ≡ fst (smash-cocone f X Y d)
  normalized-cocone-base f X Y d =
    strict-post-to-compose (fst (normalized-smash-map f X Y d))
      (cofibre-inclusion∙ f ⋀→∙ idfun∙ X)
    ∙ sym (smash-uncurry-precompose (cofibre-inclusion∙ f) (cofibre-rec∙ f d))
    ∙ cong (Iso.inv SmashAdjIso) (cofibre-rec-inclusion f d)

  normalized-cocone-base-β : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    (d : PointedCofibreCocone f (X →∙ Y ∙)) (b : typ B) (x : typ X)
    → cong (λ s → fst s (inr (b , x))) (normalized-cocone-base f X Y d) ≡ refl
  normalized-cocone-base-β {B = B} f X Y d b x =
    cong-∙ ev p (q ∙ r)
    ∙ cong₂ _∙_ (cong (λ p → cong (λ h → h (inr (b , x))) p)
        (strict-post-to-compose-β (fst (normalized-smash-map f X Y d))
          (cofibre-inclusion∙ f ⋀→∙ idfun∙ X)))
        (cong-∙ ev q r
          ∙ cong₂ _∙_
              (cong sym (smash-uncurry-precompose-β
                (cofibre-inclusion∙ f) (cofibre-rec∙ f d) b x))
              (cong (λ p → cong (λ h → fst (h b) x) p)
                (cofibre-rec-inclusion-β f d))
          ∙ sym (rUnit refl))
    ∙ sym (rUnit refl)
    where
    ev : (B ⋀∙ X) →∙ Y → typ Y
    ev s = fst s (inr (b , x))
    p : fst (post-canonical-cocone f X Y d)
      ≡ normalized-smash-map f X Y d ∘∙ (cofibre-inclusion∙ f ⋀→∙ idfun∙ X)
    p = strict-post-to-compose (fst (normalized-smash-map f X Y d))
          (cofibre-inclusion∙ f ⋀→∙ idfun∙ X)
    q : normalized-smash-map f X Y d ∘∙ (cofibre-inclusion∙ f ⋀→∙ idfun∙ X)
      ≡ Iso.inv SmashAdjIso (cofibre-rec∙ f d ∘∙ cofibre-inclusion∙ f)
    q = sym (smash-uncurry-precompose (cofibre-inclusion∙ f) (cofibre-rec∙ f d))
    r : Iso.inv SmashAdjIso (cofibre-rec∙ f d ∘∙ cofibre-inclusion∙ f)
      ≡ Iso.inv SmashAdjIso (fst d)
    r = cong (Iso.inv SmashAdjIso) (cofibre-rec-inclusion f d)

opaque
  cong-four : {T Z : Type₀} {a b c d e : T} (k : T → Z)
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e)
    → cong k (p ∙ q ∙ r ∙ s)
      ≡ cong k p ∙ cong k q ∙ cong k r ∙ cong k s
  cong-four k p q r s = cong-∙ k p (q ∙ r ∙ s)
    ∙ cong (cong k p ∙_)
        (cong-∙ k q (r ∙ s) ∙ cong (cong k q ∙_) (cong-∙ k r s))

opaque
  unfolding smash-cofibre-null smash-constant-left cofibre-inclusion-null

  canonical-null-normalized-β : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    (d : PointedCofibreCocone f (X →∙ Y ∙)) (a : typ A) (x : typ X)
    → cong (λ s → fst (normalized-smash-map f X Y d) (fst s (inr (a , x))))
        (smash-cofibre-null f X)
      ≡ cong (λ s → fst (fst s a) x) (snd d)
  canonical-null-normalized-β {A} f X Y d a x =
    cong-four ev
      (sym (smash-constant-left A (cofib∙ (fst f)) X))
      (cong (_⋀→∙ idfun∙ X) (cofibre-inclusion-null f))
      (cong ((cofibre-inclusion∙ f ∘∙ f) ⋀→∙_)
        (sym (∘∙-idˡ (idfun∙ X))))
      (⋀→∙-comp f (cofibre-inclusion∙ f) (idfun∙ X) (idfun∙ X))
    ∙ cong (refl ∙_)
        (cong (t ∙_) (sym (rUnit refl)) ∙ sym (rUnit t))
    ∙ sym (lUnit t)
    where
    ev : (A ⋀∙ X) →∙ (cofib∙ (fst f) ⋀∙ X) → typ Y
    ev s = fst (normalized-smash-map f X Y d) (fst s (inr (a , x)))
    t : pt Y ≡ fst (fst (fst d) (fst f a)) x
    t = cong (λ s → fst (fst s a) x) (snd d)

opaque
  normalized-cocones-agree : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    (hom : isHomogeneous Y) (d : PointedCofibreCocone f (X →∙ Y ∙))
    → post-canonical-cocone f X Y d ≡ smash-cocone f X Y d
  normalized-cocones-agree {A} f X Y hom d =
    smash-cocone-path hom f (post-canonical-cocone f X Y d)
      (smash-cocone f X Y d) (normalized-cocone-base f X Y d) pair
    where
    pair : (a : typ A) (x : typ X)
      → cong (λ s → fst s (inr (a , x)))
          (snd (post-canonical-cocone f X Y d)
            ∙ cong (_∘∙ (f ⋀→∙ idfun∙ X)) (normalized-cocone-base f X Y d))
        ≡ cong (λ s → fst s (inr (a , x))) (snd (smash-cocone f X Y d))
    pair a x =
      cong-∙ (λ s → fst s (inr (a , x)))
        (snd (post-canonical-cocone f X Y d))
        (cong (_∘∙ (f ⋀→∙ idfun∙ X)) (normalized-cocone-base f X Y d))
      ∙ cong₂ _∙_
          (strict-post-cocone-β (f ⋀→∙ idfun∙ X)
            (fst (normalized-smash-map f X Y d)) (canonical-smash-cocone f X)
            (inr (a , x))
          ∙ canonical-null-normalized-β f X Y d a x)
          (normalized-cocone-base-β f X Y d (fst f a) x)
      ∙ sym (rUnit (cong (λ s → fst (fst s a) x) (snd d)))
      ∙ sym (smash-cocone-β f X Y d a x)

opaque
  canonical-comparison-is-rec : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
    → cofibre-rec∙ (f ⋀→∙ idfun∙ X) (canonical-smash-cocone f X)
      ≡ cofibre-smash-comparison∙ f X
  canonical-comparison-is-rec f X = ΣPathP
    (funExt (λ { (inl tt) → refl ; (inr b) → refl ; (push a i) → refl }) , refl)

  normalized-comparison : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    (hom : isHomogeneous Y) (d : PointedCofibreCocone f (X →∙ Y ∙))
    → cofibre-rec∙ (f ⋀→∙ idfun∙ X) (smash-cocone f X Y d)
      ≡ normalized-smash-map f X Y d ∘∙ cofibre-smash-comparison∙ f X
  normalized-comparison f X Y hom d =
    cong (cofibre-rec∙ (f ⋀→∙ idfun∙ X)) (sym (normalized-cocones-agree f X Y hom d))
    ∙ cofibre-rec-strict-post (f ⋀→∙ idfun∙ X)
        (fst (normalized-smash-map f X Y d)) (canonical-smash-cocone f X)
    ∙ cong (strict-post (fst (normalized-smash-map f X Y d)))
        (canonical-comparison-is-rec f X)
    ∙ strict-post-to-compose (fst (normalized-smash-map f X Y d))
        (cofibre-smash-comparison∙ f X)

  cofibre-smash-maps-isEquiv : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
    → isHomogeneous Y
    → isEquiv (λ (g : (cofib∙ (fst f) ⋀∙ X) →∙ Y)
        → g ∘∙ cofibre-smash-comparison∙ f X)
  cofibre-smash-maps-isEquiv f X Y hom = second-in-isEquiv-comp→isEquiv
    (normalized-smash-map f X Y)
    (λ g → g ∘∙ cofibre-smash-comparison∙ f X)
    (λ d → cofibre-rec∙ (f ⋀→∙ idfun∙ X) (smash-cocone f X Y d))
    (snd (compEquiv (cofibre-rec∙ f , cofibre-rec-isEquiv f)
      (isoToEquiv (invIso SmashAdjIso))))
    (snd (compEquiv (smash-cocone f X Y , smash-cocone-isEquiv f X Y)
      (cofibre-rec∙ (f ⋀→∙ idfun∙ X) , cofibre-rec-isEquiv (f ⋀→∙ idfun∙ X))))
    (funExt (normalized-comparison f X Y hom))
