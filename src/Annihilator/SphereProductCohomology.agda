{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Annihilator.SphereProductCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (Pointed ; pt ; _→∙_)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Data.Sigma using (_×_ ; ΣPathP ; prodIso)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms using (GroupHom ; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂ ; squash₂)
open import Cubical.HITs.Sn using (S₊ ; S₊∙)
open import Cubical.ZCohomology.Base using (coHomK ; coHomK-ptd ; coHom)
open import Cubical.ZCohomology.GroupStructure
  using (0ₖ ; _+ₖ_ ; -ₖ_ ; _-ₖ_ ; assocₖ ; lUnitₖ ; rUnitₖ
        ; lCancelₖ ; rCancelₖ ; _+ₕ_ ; assocₕ ; commₕ ; coHomFun ; coHomGr)
open import Cubical.ZCohomology.Properties using (isHomogeneousKn)
open import Cubical.ZCohomology.Gysin using (genFunSpace ; module g-base)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_ ; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (rightDistr-⌣)

-- Translation of analysis/16-sphere-product-cohomology.md.
-- All cohomology and mapping spaces use the old coHomK model.
-- No CP²/James basis, connecting-map computation, or homotopy-group claim.

-- §1. The algebra of EM→-charac, without changing the target model.
KnMapIso : ∀ {ℓ} {A : Pointed ℓ} (n : ℕ)
  → Iso (fst A → coHomK n) ((A →∙ coHomK-ptd n) × coHomK n)
Iso.fun (KnMapIso {A = A} n) f =
  ((λ x → _-ₖ_ {n = n} (f x) (f (pt A))) , rCancelₖ n (f (pt A)))
  , f (pt A)
Iso.inv (KnMapIso n) (f , a) x = _+ₖ_ {n = n} (fst f x) a
Iso.sec (KnMapIso {A = A} n) ((f , p) , a) =
  ΣPathP (→∙Homogeneous≡ (isHomogeneousKn n)
    (funExt (λ x → (λ j → _-ₖ_ {n = n} (_+ₖ_ {n = n} (f x) a) (q j))
      ∙ sym (assocₖ n (f x) a (-ₖ_ {n = n} a))
      ∙ cong (_+ₖ_ {n = n} (f x)) (rCancelₖ n a)
      ∙ rUnitₖ n (f x)))
    , q)
  where
  q : _+ₖ_ {n = n} (f (pt A)) a ≡ a
  q = cong (λ z → _+ₖ_ {n = n} z a) p ∙ lUnitₖ n a
Iso.ret (KnMapIso {A = A} n) f =
  funExt λ x → sym (assocₖ n (f x) (-ₖ_ {n = n} (f (pt A))) (f (pt A)))
    ∙ cong (_+ₖ_ {n = n} (f x)) (lCancelₖ n (f (pt A)))
    ∙ rUnitₖ n (f x)

private
  functions-pairIso : ∀ {ℓ ℓ' ℓ''}
    {Y : Type ℓ} {A : Type ℓ'} {B : Type ℓ''}
    → Iso ((Y → A) × (Y → B)) (Y → A × B)
  Iso.fun functions-pairIso (u , v) y = u y , v y
  Iso.inv functions-pairIso f = (λ y → fst (f y)) , (λ y → snd (f y))
  Iso.sec functions-pairIso _ = refl
  Iso.ret functions-pairIso _ = refl

  swappedUncurryIso : ∀ {ℓ ℓ' ℓ''}
    {S : Type ℓ} {Y : Type ℓ'} {A : Type ℓ''}
    → Iso (Y → S → A) (S × Y → A)
  Iso.fun swappedUncurryIso f (s , y) = f y s
  Iso.inv swappedUncurryIso f y s = f (s , y)
  Iso.sec swappedUncurryIso _ = refl
  Iso.ret swappedUncurryIso _ = refl

-- Pullback is additive by judgmental equality on representatives.
coHomFun-add : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'}
  (n : ℕ) (f : A → B) (u v : coHom n B)
  → coHomFun n f (_+ₕ_ {n = n} u v)
  ≡ _+ₕ_ {n = n} (coHomFun n f u) (coHomFun n f v)
coHomFun-add n f =
  ST.elim2 (λ _ _ → isOfHLevelPath 2 squash₂ _ _) (λ _ _ → refl)

-- The four-term rearrangement needed in §3, using only associativity
-- and commutativity of the old cohomology addition.
coHom-add-interchange : ∀ {ℓ} {A : Type ℓ} (n : ℕ)
  (a b c d : coHom n A)
  → _+ₕ_ {n = n} (_+ₕ_ {n = n} a b) (_+ₕ_ {n = n} c d)
  ≡ _+ₕ_ {n = n} (_+ₕ_ {n = n} a c) (_+ₕ_ {n = n} b d)
coHom-add-interchange n a b c d =
  sym (assocₕ n a b (c ⊕ d))
  ∙ cong (a ⊕_) (assocₕ n b c d)
  ∙ cong (λ t → a ⊕ (t ⊕ d)) (commₕ n b c)
  ∙ cong (a ⊕_) (sym (assocₕ n c b d))
  ∙ assocₕ n a c (b ⊕ d)
  where
  _⊕_ = _+ₕ_ {n = n}

module _ {ℓ : Level} (k i : ℕ) (Y : Type ℓ) where
  private
    N : ℕ
    N = i +' k

    X : Type ℓ
    X = S₊ k × Y

  -- §2. Coefficient first, ordinary pullback second.
  gIso : Iso (coHomK i) (S₊∙ k →∙ coHomK-ptd N)
  gIso = equivToIso (g-base.g k i , g-base.isEquiv-g k i)

  rawIso : Iso ((Y → coHomK i) × (Y → coHomK N)) (X → coHomK N)
  rawIso = compIso functions-pairIso
    (compIso (codomainIso (prodIso gIso idIso))
      (compIso (codomainIso (invIso (KnMapIso {A = S₊∙ k} N)))
        swappedUncurryIso))

  rawIso-β : (u : Y → coHomK i) (v : Y → coHomK N)
    → Iso.fun rawIso (u , v)
    ≡ (λ (s , y) → _+ₖ_ {n = N}
        (_⌣ₖ_ {n = i} {m = k} (u y) (fst (genFunSpace k) s)) (v y))
  rawIso-β u v = refl

  carrierIso : Iso (coHom i Y × coHom N Y) (coHom N X)
  carrierIso = compIso (invIso ST.setTruncOfProdIso) (ST.setTruncIso rawIso)

  -- §3. The cohomology map itself is the explicit cup/pullback map,
  -- not a group structure transported across the carrier isomorphism.
  γ : coHom k X
  γ = coHomFun k fst ∣ fst (genFunSpace k) ∣₂

  θ : coHom i Y × coHom N Y → coHom N X
  θ (u , v) = _+ₕ_ {n = N}
    (_⌣_ {n = i} {m = k} (coHomFun i snd u) γ)
    (coHomFun N snd v)

  θ-β : (u : Y → coHomK i) (v : Y → coHomK N)
    → θ (∣ u ∣₂ , ∣ v ∣₂)
    ≡ ∣ (λ (s , y) → _+ₖ_ {n = N}
          (_⌣ₖ_ {n = i} {m = k} (u y) (fst (genFunSpace k) s)) (v y)) ∣₂
  θ-β u v = refl

  carrierIso-agrees : (p : coHom i Y × coHom N Y)
    → Iso.fun carrierIso p ≡ θ p
  carrierIso-agrees =
    ST.prodElim (λ _ → isOfHLevelPath 2 squash₂ _ _) (λ _ _ → refl)

  isEquiv-θ : isEquiv θ
  isEquiv-θ = subst isEquiv (funExt carrierIso-agrees) (snd (isoToEquiv carrierIso))

  private
    coefficient : coHom i Y → coHom N X
    coefficient u = _⌣_ {n = i} {m = k} (coHomFun i snd u) γ

    coefficient-add : (u u' : coHom i Y)
      → coefficient (_+ₕ_ {n = i} u u')
      ≡ _+ₕ_ {n = N} (coefficient u) (coefficient u')
    coefficient-add u u' =
      cong (λ t → _⌣_ {n = i} {m = k} t γ) (coHomFun-add i snd u u')
      ∙ rightDistr-⌣ i k (coHomFun i snd u) (coHomFun i snd u') γ

  θ-add : (p q : coHom i Y × coHom N Y)
    → θ (_+ₕ_ {n = i} (fst p) (fst q) , _+ₕ_ {n = N} (snd p) (snd q))
    ≡ _+ₕ_ {n = N} (θ p) (θ q)
  θ-add (u , v) (u' , v') =
    cong₂ (_+ₕ_ {n = N}) (coefficient-add u u') (coHomFun-add N snd v v')
    ∙ coHom-add-interchange N (coefficient u) (coefficient u')
        (coHomFun N snd v) (coHomFun N snd v')

  sphereProductGroupHom : GroupHom
    (DirProd (coHomGr i Y) (coHomGr N Y)) (coHomGr N X)
  sphereProductGroupHom = θ , makeIsGroupHom θ-add

  sphereProductGroupEquiv : GroupEquiv
    (DirProd (coHomGr i Y) (coHomGr (i +' k) Y))
    (coHomGr (i +' k) (S₊ k × Y))
  sphereProductGroupEquiv = (θ , isEquiv-θ) , snd sphereProductGroupHom

  sphereProductGroupEquiv-β : (u : Y → coHomK i) (v : Y → coHomK N)
    → fst (fst sphereProductGroupEquiv) (∣ u ∣₂ , ∣ v ∣₂)
    ≡ ∣ (λ (s , y) → _+ₖ_ {n = N}
          (_⌣ₖ_ {n = i} {m = k} (u y) (fst (genFunSpace k) s)) (v y)) ∣₂
  sphereProductGroupEquiv-β u v = refl
