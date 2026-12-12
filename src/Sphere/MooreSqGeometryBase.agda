{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqGeometryBase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge using (_⋁_)
open import Cubical.HITs.SmashProduct
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀→∙-comp)
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.RPn using (RP²; point; line; square)
open import Sphere.MooreSqSuspension using (P; P∙; sphere-double)

private
  -- Fill a square contracting p, with the prescribed endpoint sym q.
  contract-square : {Y : Type₀} {a b : Y} {p q : a ≡ b}
    → p ≡ q → Square refl (sym q) p refl
  contract-square {q = q} e = subst
    (λ p → Square refl (sym q) p refl) (sym e)
    (λ i j → q (i ∧ ~ j))

opaque
  smash-constant-left : (A B X : Pointed₀)
    → (const∙ A B ⋀→∙ idfun∙ X) ≡ const∙ (A ⋀∙ X) (B ⋀∙ X)
  smash-constant-left A B X = ΣPathP
    (funExt (⋀-fun≡ _ _ refl
      (λ ax → sym (push (inr (snd ax))))
      (λ a → contract-square
        (sym (rUnit (push (inl (pt B))))
          ∙ (λ i j → push (push tt i) j)))
      (λ x → contract-square (sym (rUnit (push (inr x)))))) , refl)

cofibre-inclusion∙ : {A B : Pointed₀} (f : A →∙ B)
  → B →∙ cofib∙ (fst f)
cofibre-inclusion∙ {A = A} f = inr ,
  sym (push (pt A) ∙ cong inr (snd f))

opaque
  cofibre-inclusion-null : {A B : Pointed₀} (f : A →∙ B)
    → const∙ A (cofib∙ (fst f)) ≡ cofibre-inclusion∙ f ∘∙ f
  cofibre-inclusion-null {A = A} {B = B} f = ΣPathP
    (funExt push , ((λ i j → push (pt A) (i ∧ ~ j)) ▷ sym correction))
    where
    p : Path (cofib (fst f)) (inl tt) (inr (fst f (pt A)))
    p = push (pt A)
    q : Path (cofib (fst f)) (inr (fst f (pt A))) (inr (pt B))
    q = cong inr (snd f)
    correction : q ∙ sym (p ∙ q) ≡ sym p
    correction = cong (q ∙_) (symDistr p q)
      ∙ assoc q (sym q) (sym p)
      ∙ cong (_∙ sym p) (rCancel q)
      ∙ sym (lUnit (sym p))

  smash-cofibre-null : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
    → const∙ (A ⋀∙ X) (cofib∙ (fst f) ⋀∙ X)
      ≡ (cofibre-inclusion∙ f ⋀→∙ idfun∙ X) ∘∙ (f ⋀→∙ idfun∙ X)
  smash-cofibre-null {A = A} f X =
    sym (smash-constant-left A (cofib∙ (fst f)) X)
    ∙ cong (_⋀→∙ idfun∙ X) (cofibre-inclusion-null f)
    ∙ cong ((cofibre-inclusion∙ f ∘∙ f) ⋀→∙_)
        (sym (∘∙-idˡ (idfun∙ X)))
    ∙ ⋀→∙-comp f (cofibre-inclusion∙ f) (idfun∙ X) (idfun∙ X)

-- The canonical comparison of step (c), including its entire attaching
-- homotopy.  An equivalence assertion is deliberately separate.
cofibre-smash-comparison : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
  → cofib (f ⋀→ idfun∙ X) → cofib∙ (fst f) ⋀ X
cofibre-smash-comparison f X (inl tt) = inl tt
cofibre-smash-comparison f X (inr b) =
  (cofibre-inclusion∙ f ⋀→ idfun∙ X) b
cofibre-smash-comparison f X (push a i) = fst (smash-cofibre-null f X i) a

cofibre-smash-comparison∙ : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
  → cofib∙ (f ⋀→ idfun∙ X) →∙ (cofib∙ (fst f) ⋀∙ X)
cofibre-smash-comparison∙ f X = cofibre-smash-comparison f X , refl

cofibre-smash-comparison-inl : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
  → cofibre-smash-comparison f X (inl tt) ≡ inl tt
cofibre-smash-comparison-inl f X = refl

cofibre-smash-comparison-inr : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
  → cofibre-smash-comparison f X ∘ inr
    ≡ (cofibre-inclusion∙ f ⋀→ idfun∙ X)
cofibre-smash-comparison-inr f X = refl

cofibre-smash-comparison-push : {A B : Pointed₀} (f : A →∙ B) (X : Pointed₀)
  → (a : A ⋀ X) → cong (cofibre-smash-comparison f X) (push a)
    ≡ (λ i → fst (smash-cofibre-null f X i) a)
cofibre-smash-comparison-push f X a = refl

-- Use the negative circle orientation.  The formula for the 2-cell is
-- explicit below; compatibility with the RP² collapse is not proved here.
circle-RP² : S¹ → RP²
circle-RP² base = point
circle-RP² (loop i) = line (~ i)

opaque
  circle-double-action : {Y : Type₀} (g : S¹ → Y)
    → cong (g ∘ fst (sphere-double 0)) loop
      ≡ cong g loop ∙ cong g loop
  circle-double-action g =
    cong-∙ g (loop ∙ refl) (loop ∙ refl)
    ∙ cong₂ _∙_ (cong (cong g) (sym (rUnit loop)))
                 (cong (cong g) (sym (rUnit loop)))

  RP²-double-null : cong (circle-RP² ∘ fst (sphere-double 0)) loop ≡ refl
  RP²-double-null = circle-double-action circle-RP²
    ∙ cong (sym line ∙_) (sym square)
    ∙ rCancel (sym line)

RP²-cone : (a : S¹) → point ≡ circle-RP² (fst (sphere-double 0) a)
RP²-cone base = refl
RP²-cone (loop i) j = RP²-double-null (~ j) i

P→RP² : P → RP²
P→RP² (inl tt) = point
P→RP² (inr a) = circle-RP² a
P→RP² (push a i) = RP²-cone a i

P→RP²∙ : P∙ →∙ (RP² , point)
P→RP²∙ = P→RP² , refl

RP²-smash-comparison : (X : Pointed₀)
  → cofib (sphere-double 0 ⋀→ idfun∙ X) → (RP² , point) ⋀ X
RP²-smash-comparison X =
  (P→RP²∙ ⋀→ idfun∙ X) ∘ cofibre-smash-comparison (sphere-double 0) X

RP²-smash-comparison∙ : (X : Pointed₀)
  → cofib∙ (sphere-double 0 ⋀→ idfun∙ X) →∙ ((RP² , point) ⋀∙ X)
RP²-smash-comparison∙ X = RP²-smash-comparison X , refl

RP²-smash-comparison-inr : (X : Pointed₀) (b : (S¹ , base) ⋀ X)
  → RP²-smash-comparison X (inr b)
    ≡ (P→RP²∙ ⋀→ idfun∙ X)
        ((cofibre-inclusion∙ (sphere-double 0) ⋀→ idfun∙ X) b)
RP²-smash-comparison-inr X b = refl

RP²-smash-comparison-push : (X : Pointed₀) (a : (S¹ , base) ⋀ X)
  → cong (RP²-smash-comparison X) (push a)
    ≡ (λ i → (P→RP²∙ ⋀→ idfun∙ X)
               (fst (smash-cofibre-null (sphere-double 0) X i) a))
RP²-smash-comparison-push X a = refl
