{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteCommutativeProductRestriction where

-- Extension by the actual monoid unit does not change a finite
-- product over a decidable propositional subset.  Enumerations of the
-- ambient set and subset need not be order compatible.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (_⊎_; inl; inr; ⊎-equiv; ⊎-assoc-≃)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.Data.SumFin as Fin
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Hopf.StableRecognitionFiniteCommutativeProducts as Products

module Over (Y : Type) (unit : Y) (_*_ : Y → Y → Y)
  (assoc : (a b c : Y) → (a * b) * c ≡ a * (b * c))
  (comm : (a b : Y) → a * b ≡ b * a)
  (left-unit : (a : Y) → unit * a ≡ a)
  (right-unit : (a : Y) → a * unit ≡ a) where
  private
    module P = Products.Over Y unit _*_ assoc comm left-unit right-unit
  open P public using (product)

  choose : {A B : Type} → (A → Y) → (B → Y) → A ⊎ B → Y
  choose f g (inl a) = f a
  choose f g (inr b) = g b

  product-unit : (n : ℕ) → product n (λ _ → unit) ≡ unit
  product-unit zero = refl
  product-unit (suc n) = cong (unit *_) (product-unit n) ∙ left-unit unit

  product-sum : (n m : ℕ) (f : Fin.Fin n → Y) (g : Fin.Fin m → Y)
    → product (n + m) (λ i → choose f g (invEq (Fin.SumFin⊎≃ n m) i))
      ≡ product n f * product m g
  product-sum zero m f g = sym (left-unit (product m g))
  product-sum (suc n) m f g =
    cong (λ h → f (inl tt) * product (n + m) h)
      (funExt (λ i → tail-value (invEq (Fin.SumFin⊎≃ n m) i)))
    ∙ cong (f (inl tt) *_) (product-sum n m (λ i → f (inr i)) g)
    ∙ sym (assoc (f (inl tt)) (product n (λ i → f (inr i))) (product m g))
    where
    tail-value : (z : Fin.Fin n ⊎ Fin.Fin m)
      → choose f g (invEq ⊎-assoc-≃ (inr z)) ≡ choose (λ i → f (inr i)) g z
    tail-value (inl i) = refl
    tail-value (inr j) = refl

  module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N)
    (Predicate : X → Type) (prop : (x : X) → isProp (Predicate x))
    (decide : (x : X) → Dec (Predicate x))
    (M : ℕ) (sub-enumeration : Σ X Predicate ≃ Fin.Fin M) where

    extend : (Σ X Predicate → Y) → X → Y
    extend f x with decide x
    ... | yes proof = f (x , proof)
    ... | no _ = unit

    private
      Subset Complement : Type
      Subset = Σ X Predicate
      Complement = Σ[ x ∈ X ] ¬ Predicate x

      decide-complement : (x : X) → Dec (¬ Predicate x)
      decide-complement x with decide x
      ... | yes proof = no (λ absent → absent proof)
      ... | no absent = yes absent

      complement-finite = isFinOrdΣ X (N , enumeration) (λ x → ¬ Predicate x)
        (λ x → DecProp→isFinOrd
          (((¬ Predicate x) , isPropΠ (λ _ → Empty.isProp⊥)) , decide-complement x))

      K = fst complement-finite
      complement-enumeration = snd complement-finite

      partition : X → Subset ⊎ Complement
      partition x with decide x
      ... | yes proof = inl (x , proof)
      ... | no absent = inr (x , absent)

      underlying : Subset ⊎ Complement → X
      underlying (inl z) = fst z
      underlying (inr z) = fst z

      partition-section : (z : Subset ⊎ Complement) → partition (underlying z) ≡ z
      partition-section (inl (x , proof)) with decide x
      ... | yes chosen = cong inl (Σ≡Prop prop refl)
      ... | no absent = Empty.rec (absent proof)
      partition-section (inr (x , absent)) with decide x
      ... | yes proof = Empty.rec (absent proof)
      ... | no chosen = cong inr (Σ≡Prop (λ _ → isPropΠ (λ _ → Empty.isProp⊥)) refl)

      partition-retract : (x : X) → underlying (partition x) ≡ x
      partition-retract x with decide x
      ... | yes _ = refl
      ... | no _ = refl

      partition-equivalence : X ≃ Subset ⊎ Complement
      partition-equivalence = isoToEquiv
        (iso partition underlying partition-section partition-retract)

      combined : X ≃ Fin.Fin (M + K)
      combined = compEquiv
        (compEquiv partition-equivalence (⊎-equiv sub-enumeration complement-enumeration))
        (Fin.SumFin⊎≃ M K)

      extended-left : (f : Subset → Y) (z : Subset) → extend f (fst z) ≡ f z
      extended-left f (x , proof) with decide x
      ... | yes chosen = cong f (Σ≡Prop prop refl)
      ... | no absent = Empty.rec (absent proof)

      extended-right : (f : Subset → Y) (z : Complement) → extend f (fst z) ≡ unit
      extended-right f (x , absent) with decide x
      ... | yes proof = Empty.rec (absent proof)
      ... | no _ = refl

      combined-value : (f : Subset → Y) (i : Fin.Fin (M + K))
        → extend f (invEq combined i)
          ≡ choose (λ j → f (invEq sub-enumeration j)) (λ _ → unit)
              (invEq (Fin.SumFin⊎≃ M K) i)
      combined-value f i = on-sum (invEq (Fin.SumFin⊎≃ M K) i)
        where
        on-sum : (z : Fin.Fin M ⊎ Fin.Fin K)
          → extend f (underlying (invEq (⊎-equiv sub-enumeration complement-enumeration) z))
            ≡ choose (λ j → f (invEq sub-enumeration j)) (λ _ → unit) z
        on-sum (inl j) = extended-left f (invEq sub-enumeration j)
        on-sum (inr j) = extended-right f (invEq complement-enumeration j)

    opaque
      extend-present : (f : Σ X Predicate → Y) (x : X) (proof : Predicate x)
        → extend f x ≡ f (x , proof)
      extend-present f x proof = extended-left f (x , proof)

      extend-absent : (f : Σ X Predicate → Y) (x : X) (absent : ¬ Predicate x)
        → extend f x ≡ unit
      extend-absent f x absent = extended-right f (x , absent)

    restriction : (f : Σ X Predicate → Y)
      → product N (λ i → extend f (invEq enumeration i))
        ≡ product M (λ j → f (invEq sub-enumeration j))
    restriction f = P.Reindex.equal X N (M + K) enumeration combined (extend f)
      ∙ cong (product (M + K)) (funExt (combined-value f))
      ∙ product-sum M K (λ j → f (invEq sub-enumeration j)) (λ _ → unit)
      ∙ cong (product M (λ j → f (invEq sub-enumeration j)) *_) (product-unit K)
      ∙ right-unit (product M (λ j → f (invEq sub-enumeration j)))
