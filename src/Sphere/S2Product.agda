{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}

module Sphere.S2Product where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed using (Pointed ; pt ; _→∙_)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; _+_ ; +-comm ; module PlusBis)
open PlusBis using (_+'_ ; +'≡+)
open import Cubical.Data.Sigma using (_×_ ; prodIso ; Σ-swap-Iso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup ; AbGroupEquiv)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.CommRing using (CommRing ; CommRing→Ring ; CommRing→AbGroup)
open import Cubical.Algebra.Ring using (RingStr)
import Cubical.HITs.SetTruncation as ST
open ST using (∣_∣₂ ; squash₂)
open import Cubical.HITs.Sn using (S₊ ; S₊∙ ; ptSn ; sphereElim)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM ; EM∙ ; hLevelEM ; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using (_⌣ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base
  using (coHom ; coHomGr ; coHomFun ; coHomHom ; _+ₕ_ ; 0ₕ ; assocₕ ; commₕ ; EM→-charac)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_ ; distrL⌣)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
  using (gen-HⁿSⁿ-raw ; gen-HⁿSⁿ-raw↦1 ; Hⁿ[Sⁿ,G]≅G ; isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module ⌣Eq)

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
  Iso.fun swappedUncurryIso f (x , y) = f y x
  Iso.inv swappedUncurryIso f y x = f (x , y)
  Iso.sec swappedUncurryIso _ = refl
  Iso.ret swappedUncurryIso _ = refl

-- EM is not injective as an Agda type family: keep the degree and
-- coefficient group explicit, including in statements of algebraic laws.
private
  add : ∀ {ℓ ℓ'} (G : AbGroup ℓ) (n : ℕ) {A : Type ℓ'}
    → coHom n G A → coHom n G A → coHom n G A
  add G n = _+ₕ_ {n = n} {G = G}

opaque
  coHomFun-add : ∀ {ℓ ℓ' ℓ''} {G : AbGroup ℓ}
    {A : Type ℓ'} {B : Type ℓ''} (n : ℕ) (f : A → B)
    (u v : coHom n G B)
    → coHomFun {G = G} n f (add G n u v)
     ≡ add G n (coHomFun {G = G} n f u) (coHomFun {G = G} n f v)
  coHomFun-add {G = G} {A = A} {B = B} n f =
    ST.elim2 (λ _ _ → isOfHLevelPath 2 (squash₂ {A = A → EM G n}) _ _)
      (λ _ _ → refl)

  coHom-add-interchange : ∀ {ℓ ℓ'} {G : AbGroup ℓ} {A : Type ℓ'}
    (n : ℕ) (a b c d : coHom n G A)
    → add G n (add G n a b) (add G n c d)
     ≡ add G n (add G n a c) (add G n b d)
  coHom-add-interchange {G = G} {A = A} n a b c d =
    sym (assocₕ n {G = G} {A = A} a b (add G n c d))
    ∙ cong (add G n a) (assocₕ n {G = G} {A = A} b c d)
    ∙ cong (λ t → add G n a (add G n t d)) (commₕ n {G = G} {A = A} b c)
    ∙ cong (add G n a) (sym (assocₕ n {G = G} {A = A} c b d))
    ∙ assocₕ n {G = G} {A = A} a c (add G n b d)

  coHom-subst-add : ∀ {ℓ ℓ'} {G : AbGroup ℓ} {A : Type ℓ'}
    {n k : ℕ} (p : n ≡ k) (a b : coHom n G A)
    → subst (λ j → coHom j G A) p (add G n a b)
     ≡ add G k (subst (λ j → coHom j G A) p a) (subst (λ j → coHom j G A) p b)
  coHom-subst-add {G = G} {A = A} {n = n} p a b =
    J (λ k p → subst (λ j → coHom j G A) p (add G n a b)
        ≡ add G k (subst (λ j → coHom j G A) p a) (subst (λ j → coHom j G A) p b))
      (transportRefl (add G n a b)
       ∙ sym (cong₂ (add G n) (transportRefl a) (transportRefl b))) p

-- The low-degree argument uses only that the target is a groupoid.
-- In particular, no connectivity assumption on Y is used.
private
  lowDegreeRawIso : ∀ {ℓ ℓ'} {A : Type ℓ} {Y : Type ℓ'}
    → isGroupoid A → Iso (Y → A) (S₊ 2 × Y → A)
  Iso.fun (lowDegreeRawIso hA) f (x , y) = f y
  Iso.inv (lowDegreeRawIso hA) f y = f (ptSn 2 , y)
  Iso.sec (lowDegreeRawIso hA) f = funExt λ (x , y) →
    sphereElim 1 (λ z → hA (f (ptSn 2 , y)) (f (z , y))) refl x
  Iso.ret (lowDegreeRawIso hA) f = refl

opaque
  cup-generator-isEquiv : ∀ {ℓ} (R : CommRing ℓ) (k m : ℕ)
    → isEquiv (⌣Eq.g-comm R k m)
  cup-generator-isEquiv R k m =
    snd (⌣Eq.isEquivBiImpl R k m) (⌣Eq.g-cute-equiv R m k)

  generator-normalization : ∀ {ℓ} (R : CommRing ℓ) (n : ℕ)
    → fst (fst (Hⁿ[Sⁿ,G]≅G (CommRing→AbGroup R) n))
        ∣ fst (gen-HⁿSⁿ-raw (CommRing→Ring R) (suc n)) ∣₂
     ≡ RingStr.1r (snd (CommRing→Ring R))
  generator-normalization R n = gen-HⁿSⁿ-raw↦1 (CommRing→Ring R) (suc n)

-- Keep both sphere and coefficient degrees abstract while checking cup laws.
module Generic {ℓ ℓ' : Level} (R : CommRing ℓ) (Y : Type ℓ') (k : ℕ) where
  private
    G = CommRing→AbGroup R
    Rring = CommRing→Ring R
    X = S₊ k × Y

  s-raw : S₊∙ k →∙ EM∙ G k
  s-raw = gen-HⁿSⁿ-raw Rring k

  -- The positive library generator, normalized to 1 (no sign change).
  s : coHom k G (S₊ k)
  s = ∣ fst s-raw ∣₂

  γ : coHom k G X
  γ = coHomFun {A = X} {B = S₊ k} {G = G} k fst s

  pr₂* : (n : ℕ) → coHom n G Y → coHom n G X
  pr₂* n = coHomFun {A = X} {B = Y} {G = G} n snd

  cupCoefficient : (m : ℕ) → coHom m G Y → coHom (k +' m) G X
  cupCoefficient m w = _⌣_ {G'' = Rring} {A = X} {n = k} {m = m} γ (pr₂* m w)

  opaque
    cupCoefficient-add : (m : ℕ) (w w' : coHom m G Y)
      → cupCoefficient m (add G m w w')
       ≡ add G (k +' m) (cupCoefficient m w) (cupCoefficient m w')
    cupCoefficient-add m w w' =
      cong (_⌣_ {G'' = Rring} {A = X} {n = k} {m = m} γ)
        (coHomFun-add {G = G} {A = X} {B = Y} m snd w w')
      ∙ distrL⌣ {G'' = Rring} {A = X} k m γ (pr₂* m w) (pr₂* m w')

  -- First prove the theorem in the cup library's native degree k +' m.
  module Positive (m : ℕ) where
    private
      N = k +' m

      gIso : Iso (EM G m) (S₊∙ k →∙ EM∙ G N)
      gIso = equivToIso (⌣Eq.g-comm R k m , cup-generator-isEquiv R k m)

      rawIso : Iso ((Y → EM G N) × (Y → EM G m)) (X → EM G N)
      rawIso = compIso Σ-swap-Iso
        (compIso functions-pairIso
          (compIso (codomainIso (prodIso gIso idIso))
            (compIso (codomainIso (invIso (EM→-charac {A = S₊∙ k} {G = G} N)))
              swappedUncurryIso)))

      carrierIso : Iso (coHom N G Y × coHom m G Y) (coHom N G X)
      carrierIso = compIso (invIso ST.setTruncOfProdIso) (ST.setTruncIso rawIso)

    Ψ : coHom N G Y × coHom m G Y → coHom N G X
    Ψ (a , w) = add G N (pr₂* N a) (cupCoefficient m w)

    opaque
      carrierIso-agrees : (p : coHom N G Y × coHom m G Y)
        → Iso.fun carrierIso p ≡ Ψ p
      carrierIso-agrees = ST.prodElim
        {A = Y → EM G N} {B = Y → EM G m}
        {C = λ p → Iso.fun carrierIso p ≡ Ψ p}
        (λ p → isOfHLevelPath 2 (squash₂ {A = X → EM G N})
          (Iso.fun carrierIso p) (Ψ p))
        (λ (a : Y → EM G N) (w : Y → EM G m) →
          commₕ N {G = G} {A = X} (cupCoefficient m ∣ w ∣₂) (pr₂* N ∣ a ∣₂))

      isEquiv-Ψ : isEquiv Ψ
      isEquiv-Ψ = subst isEquiv (funExt carrierIso-agrees)
        (snd (isoToEquiv carrierIso))

      Ψ-add : (p q : coHom N G Y × coHom m G Y)
        → Ψ (add G N (fst p) (fst q) , add G m (snd p) (snd q))
         ≡ add G N (Ψ p) (Ψ q)
      Ψ-add (a , w) (a' , w') =
        cong₂ (add G N)
          (coHomFun-add {G = G} {A = X} {B = Y} N snd a a')
          (cupCoefficient-add m w w')
        ∙ coHom-add-interchange {G = G} {A = X} N
          (pr₂* N a) (pr₂* N a') (cupCoefficient m w) (cupCoefficient m w')

    sphereProductGroupEquiv : AbGroupEquiv
      (AbDirProd (coHomGr N G Y) (coHomGr m G Y)) (coHomGr N G X)
    sphereProductGroupEquiv = (Ψ , isEquiv-Ψ) , makeIsGroupHom Ψ-add

    -- Reindex only the cup term, leaving the constant summand untouched.
    Ψ-at : (n : ℕ) → N ≡ n → coHom n G Y × coHom m G Y → coHom n G X
    Ψ-at n p (a , w) = add G n (pr₂* n a)
      (subst (λ j → coHom j G X) p (cupCoefficient m w))

    opaque
      isEquiv-Ψ-at : (n : ℕ) (p : N ≡ n) → isEquiv (Ψ-at n p)
      isEquiv-Ψ-at n p = J (λ n p → isEquiv (Ψ-at n p))
        (subst isEquiv
          (funExt λ (a , w) → cong (add G N (pr₂* N a))
            (sym (transportRefl (cupCoefficient m w)))) isEquiv-Ψ) p

      Ψ-at-add : (n : ℕ) (p : N ≡ n)
        (v v' : coHom n G Y × coHom m G Y)
        → Ψ-at n p (add G n (fst v) (fst v') , add G m (snd v) (snd v'))
         ≡ add G n (Ψ-at n p v) (Ψ-at n p v')
      Ψ-at-add n p (a , w) (a' , w') =
        cong₂ (add G n)
          (coHomFun-add {G = G} {A = X} {B = Y} n snd a a')
          (cong (subst (λ j → coHom j G X) p) (cupCoefficient-add m w w')
           ∙ coHom-subst-add {G = G} {A = X} {n = N} {k = n} p
             (cupCoefficient m w) (cupCoefficient m w'))
        ∙ coHom-add-interchange {G = G} {A = X} n (pr₂* n a) (pr₂* n a')
          (subst (λ j → coHom j G X) p (cupCoefficient m w))
          (subst (λ j → coHom j G X) p (cupCoefficient m w'))

    sphereProductGroupEquiv-at : (n : ℕ) (p : N ≡ n) → AbGroupEquiv
      (AbDirProd (coHomGr n G Y) (coHomGr m G Y)) (coHomGr n G X)
    sphereProductGroupEquiv-at n p =
      (Ψ-at n p , isEquiv-Ψ-at n p) , makeIsGroupHom (Ψ-at-add n p)

  cup-degree : (m : ℕ) → k +' m ≡ m + k
  cup-degree m = +'≡+ k m ∙ +-comm k m

  Ψ : (m : ℕ) → coHom (m + k) G Y × coHom m G Y → coHom (m + k) G X
  Ψ m = Positive.Ψ-at m (m + k) (cup-degree m)

  sphereProductGroupEquiv : (m : ℕ) → AbGroupEquiv
    (AbDirProd (coHomGr (m + k) G Y) (coHomGr m G Y)) (coHomGr (m + k) G X)
  sphereProductGroupEquiv m = Positive.sphereProductGroupEquiv-at m (m + k) (cup-degree m)

  sphereProductGroupEquiv-β : (m : ℕ) (a : coHom (m + k) G Y) (w : coHom m G Y)
    → fst (fst (sphereProductGroupEquiv m)) (a , w)
     ≡ add G (m + k) (pr₂* (m + k) a)
        (subst (λ j → coHom j G X) (cup-degree m) (cupCoefficient m w))
  sphereProductGroupEquiv-β m a w = refl


module _ {ℓ ℓ' : Level} (R : CommRing ℓ) (Y : Type ℓ') where
  private
    G = CommRing→AbGroup R
    Rring = CommRing→Ring R
    X = S₊ 2 × Y

  module S² = Generic R Y 2
  open S² public

  sphereCoefficientEquiv : AbGroupEquiv (coHomGr 2 G (S₊ 2)) G
  sphereCoefficientEquiv = Hⁿ[Sⁿ,G]≅G G 1

  opaque
    s↦1 : fst (fst sphereCoefficientEquiv) s ≡ RingStr.1r (snd Rring)
    s↦1 = generator-normalization R 1

  sphereProductGroupEquiv₀ : AbGroupEquiv (coHomGr 0 G Y) (coHomGr 0 G X)
  sphereProductGroupEquiv₀ =
    isoToEquiv (ST.setTruncIso
      (lowDegreeRawIso {A = EM G 0} {Y = Y} (isOfHLevelSuc 2 (hLevelEM G 0))))
    , snd (coHomHom {A = X} {B = Y} {G = G} 0 snd)

  sphereProductGroupEquiv₁ : AbGroupEquiv (coHomGr 1 G Y) (coHomGr 1 G X)
  sphereProductGroupEquiv₁ =
    isoToEquiv (ST.setTruncIso (lowDegreeRawIso {A = EM G 1} {Y = Y} (hLevelEM G 1)))
    , snd (coHomHom {A = X} {B = Y} {G = G} 1 snd)

  sphereProductGroupEquiv₀-β : (a : coHom 0 G Y)
    → fst (fst sphereProductGroupEquiv₀) a ≡ pr₂* 0 a
  sphereProductGroupEquiv₀-β a = refl

  sphereProductGroupEquiv₁-β : (a : coHom 1 G Y)
    → fst (fst sphereProductGroupEquiv₁) a ≡ pr₂* 1 a
  sphereProductGroupEquiv₁-β a = refl

  opaque
    s-square-zero : _⌣_ {G'' = Rring} {A = S₊ 2} {n = 2} {m = 2} s s
      ≡ 0ₕ 4 {G = G} {A = S₊ 2}
    s-square-zero = isContr→isProp (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G 1 1) _ _

    s⌣s≡0 : _⌣_ {G'' = Rring} {A = X} {n = 2} {m = 2} γ γ
      ≡ 0ₕ 4 {G = G} {A = X}
    s⌣s≡0 = cong (coHomFun {A = X} {B = S₊ 2} {G = G} 4 fst) s-square-zero
