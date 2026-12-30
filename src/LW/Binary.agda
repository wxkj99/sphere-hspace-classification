{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.Binary where

-- Remember the contractions on both axes and their common value at the origin.
open import Topology
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel; lUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathl-isEquiv; compPathrEquiv)
open import Cubical.Data.Sigma
open import LW.Cover

private
  common : {A : Type} {a b t : A} (p : a ≡ b) (x y : a ≡ t)
    → Iso (Σ[ c ∈ b ≡ t ] ((p ∙ c ≡ x) × (p ∙ c ≡ y))) (y ≡ x ∙ refl)
  common {t = t} p x y = compIso (invIso Σ-assoc-Iso)
    (compIso (Σ-contractFstIso {B = λ u → p ∙ fst u ≡ y} c)
      (compIso (iso sym sym (λ _ → refl) (λ _ → refl))
        (equivToIso (compPathrEquiv (snd (fst c) ∙ rUnit x)))))
    where
    c = equiv-proof (compPathl-isEquiv {z = t} p) x

module At (C T : Pointed ℓ-zero) where
  private
    V = typ C
    b = pt C
    t = pt T

  module _ (X : Line) where
    insert : Pts X → V → Pts X → V
    insert i v = invEq (atPair X i (λ _ → V)) (v , b)

    center : (i : Pts X) → insert i b ≡ (λ _ → b)
    center i = retEq (atPair X i (λ _ → V)) (λ _ → b)

    Operation = Σ[ f ∈ ((Pts X → V) → typ T) ]
      Σ[ h ∈ ((i : Pts X) (a : V) → f (insert i a) ≡ t) ]
      Σ[ c ∈ f (λ _ → b) ≡ t ] ((i : Pts X) → cong f (center i) ∙ c ≡ h i b)

    build : ∀ (f : (Pts X → V) → typ T) → f (λ _ → b) ≡ t
      → (∀ i a → f (insert i a) ≡ t) → Operation
    build f c h = f , (λ i a → (h i a ∙ sym (h i b)) ∙ p i) , c ,
      λ i → lUnit (p i) ∙ cong (_∙ p i) (sym (rCancel (h i b)))
      where
      p : ∀ i → f (insert i b) ≡ t
      p i = cong f (center i) ∙ c

  private
    Flat = Σ[ f ∈ (V → V → typ T) ] Σ[ α ∈ ((x : V) → f x b ≡ t) ]
      Σ[ β ∈ ((y : V) → f b y ≡ t) ] (β b ≡ α b ∙ refl)

    ordered : Iso (Operation B) Flat
    ordered = Σ-cong-iso (compIso (domIso ΠPair×Iso) curryIso) λ f →
      compIso (Σ-cong-iso ΠPair×Iso λ h →
        compIso (Σ-cong-iso-snd λ _ → ΠPair×Iso)
          (common (cong f (center B fzero)) (h fzero b) (h fone b)))
        Σ-assoc-Iso

    curry : Iso Flat (C →∙ (C →∙ T ∙))
    Iso.fun curry (f , α , h) = (λ x → f x , α x) , funExt∙ h
    Iso.inv curry (f , p) = (λ x → fst (f x)) , (λ x → snd (f x)) , funExt∙⁻ p
    Iso.sec curry (f , p) i = f , secEq (funExt∙≃ (f b) (const∙ C T)) p i
    Iso.ret curry (f , α , h) i = f , α , retEq (funExt∙≃ (f b , α b) (const∙ C T)) h i

  binary : Iso (Operation B) (C →∙ (C →∙ T ∙))
  binary = compIso ordered curry
