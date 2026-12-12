{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}

module Annihilator.WhiteheadHopf4 where

-- The Whitehead square on S⁴ has Hopf invariant of absolute value 2.
-- This follows the S² proof in Cubical.Homotopy.HopfInvariant.Brunerie,
-- using the θ-normalized sphere-product isomorphism in dimension 8.

open import Cubical.Homotopy.HopfInvariant.Base
open import Cubical.Homotopy.WhiteheadProducts.Base
open import Cubical.Homotopy.WhiteheadProducts.Properties
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Int hiding (_+'_)
open import Cubical.Data.Nat hiding (_+_)
open import Cubical.Data.Unit
open import Cubical.Data.Sum renaming (rec to ⊎rec)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication
open import Cubical.HITs.Join
open import Cubical.HITs.Susp
open import Cubical.HITs.Wedge
open import Cubical.HITs.Truncation
open import Cubical.HITs.SetTruncation
  renaming (elim to sElim ; elim2 to sElim2 ; map to sMap)
open import Cubical.HITs.PropositionalTruncation
  renaming (map to pMap ; rec to pRec)
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.ZAction
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Instances.Unit
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.MayerVietorisUnreduced
open import Cubical.ZCohomology.Groups.Sn
open import Cubical.ZCohomology.Groups.Wedge
open import Cubical.ZCohomology.Groups.SphereProduct
open import Cubical.ZCohomology.RingStructure.CupProduct
open import Cubical.ZCohomology.RingStructure.RingLaws
open import Cubical.ZCohomology.RingStructure.GradedCommutativity
import Annihilator.SphereProductCohomology as SP

open Iso
open IsGroupHom
open PlusBis

-- The stock join convention, with sphere dimensions (3,3).
W₄ : S₊ 7 → S₊∙ 4 ⋁ S₊∙ 4
W₄ = joinTo⋁ {A = S₊∙ 3} {B = S₊∙ 3} ∘ inv (IsoSphereJoin 3 3)

fold∘W₄ : S₊ 7 → S₊ 4
fold∘W₄ = fold⋁ ∘ W₄

fold∘W₄∙ : S₊∙ 7 →∙ S₊∙ 4
fold∘W₄∙ = fold∘W₄ , refl

-- Only the dimension-independent comparison from BrunerieNumber is used.
fold∘W₄≡Whitehead : fold∘W₄∙ ≡ [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ]
fold∘W₄≡Whitehead = sym (∘∙-idˡ fold∘W₄∙)
  ∙ ΣPathP (funExt (main ∘ sphere→Join 3 3) , refl)
  where
  main : (x : join (S₊ 3) (S₊ 3))
    → fold⋁ (joinTo⋁ {A = S₊∙ 3} {B = S₊∙ 3} x)
    ≡ fst [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ]-pre x
  main (inl x) = refl
  main (inr x) = refl
  main (push a b i) j = help j i
    where
    help : cong (fold⋁ ∘ joinTo⋁ {A = S₊∙ 3} {B = S₊∙ 3}) (push a b)
      ≡ (σS b ∙ refl) ∙ σS a ∙ refl
    help = cong-∙∙ fold⋁ _ _ _
      ∙ doubleCompPath≡compPath _ _ _
      ∙ cong₂ _∙_ (rUnit _) (sym (lUnit (σS a)) ∙ rUnit (σS a))

Whitehead-square₄≡fold :
  [ ∣ idfun∙ (S₊∙ 4) ∣₂ ∣ ∣ idfun∙ (S₊∙ 4) ∣₂ ]π' ≡ ∣ fold∘W₄ , refl ∣₂
Whitehead-square₄≡fold = cong ∣_∣₂ (sym fold∘W₄≡Whitehead)

H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ : coHom 4 (S₊ 4 × S₊ 4)
H⁴-S⁴×S⁴-genₗ = ∣ (λ z → ∣ fst z ∣ₕ) ∣₂
H⁴-S⁴×S⁴-genᵣ = ∣ (λ z → ∣ snd z ∣ₕ) ∣₂

abstract
  comm44 : {A : Type} (x y : coHom 4 A) → x ⌣ y ≡ y ⌣ x
  comm44 {A} x y = gradedComm-⌣ 4 4 x y
    ∙ -ₕ^-EvenEven 4 4 refl refl
        (subst (λ k → coHom k A) (+'-comm 4 4) (y ⌣ x))
    ∙ cong (λ p → subst (λ k → coHom k A) p (y ⌣ x))
        (isSetℕ 8 8 (+'-comm 4 4) refl)
    ∙ transportRefl (y ⌣ x)

  H⁸-S⁴-prop : isProp (coHom 8 (S₊ 4))
  H⁸-S⁴-prop = isContr→isProp
    (isOfHLevelRetractFromIso 0
      (fst (Hⁿ-Sᵐ≅0 7 3 (λ p → snotz (cong (predℕ ∘ predℕ ∘ predℕ) p))))
      isContrUnit)

private
  gen₄ : coHom 4 (S₊ 4)
  gen₄ = ∣ ∣_∣ₕ ∣₂

  projectionIso : GroupIso
    (DirProd (coHomGr 4 (S₊ 4)) (coHomGr 8 (S₊ 4))) (coHomGr 4 (S₊ 4))
  fun (fst projectionIso) = fst
  inv (fst projectionIso) u = u , 0ₕ 8
  sec (fst projectionIso) u = refl
  ret (fst projectionIso) (u , v) = ΣPathP (refl , H⁸-S⁴-prop _ _)
  snd projectionIso = makeIsGroupHom (λ _ _ → refl)

-- Replacement for the S²-only cup-generator lemma. Normalize using θ,
-- rather than assuming an orientation for the stock sphere-product iso.
opaque
  cupIso₄ : GroupIso (coHomGr 8 (S₊ 4 × S₊ 4)) ℤGroup
  cupIso₄ = compGroupIso
    (invGroupIso (GroupEquiv→GroupIso (SP.sphereProductGroupEquiv 4 4 (S₊ 4))))
    (compGroupIso projectionIso (Hⁿ-Sⁿ≅ℤ 3))

-- Prove the inverse/composite calculation with variables, not cup terms.
opaque
  inverse-composite-at-gen : ∀ {ℓ ℓ'} {G : Group ℓ} {K : Group ℓ'}
    (e : GroupEquiv G K) (ψ : GroupIso G ℤGroup) (x : fst G)
    → fun (fst ψ) x ≡ 1
    → fun (fst (compGroupIso (invGroupIso (GroupEquiv→GroupIso e)) ψ))
        (fst (fst e) x) ≡ 1
  inverse-composite-at-gen e ψ x p =
    cong (fun (fst ψ)) (retEq (fst e) x) ∙ p

opaque
  θ-at-gen :
    fst (fst (SP.sphereProductGroupEquiv 4 4 (S₊ 4)))
      (gen₄ , 0ₕ {A = S₊ 4} 8)
    ≡ _+ₕ_ {A = S₊ 4 × S₊ 4} {n = 8}
        (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4}
          H⁴-S⁴×S⁴-genᵣ H⁴-S⁴×S⁴-genₗ)
        (0ₕ {A = S₊ 4 × S₊ 4} 8)
  θ-at-gen =
    SP.sphereProductGroupEquiv-β 4 4 (S₊ 4)
      (λ (y : S₊ 4) → ∣ y ∣ₕ) (λ (_ : S₊ 4) → 0ₖ 8)
    ∙ representatives
    where
    representatives :
      ∣ (λ (z : S₊ 4 × S₊ 4) → _+ₖ_ {n = 8}
          (_⌣ₖ_ {n = 4} {m = 4} ∣ snd z ∣ₕ ∣ fst z ∣ₕ) (0ₖ 8)) ∣₂
      ≡ _+ₕ_ {A = S₊ 4 × S₊ 4} {n = 8}
          (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4}
            H⁴-S⁴×S⁴-genᵣ H⁴-S⁴×S⁴-genₗ)
          (0ₕ {A = S₊ 4 × S₊ 4} 8)
    representatives = refl

opaque
  unfolding cupIso₄
  cupIso₄-fun : (y : fst (coHomGr 8 (S₊ 4 × S₊ 4)))
    → fun (fst cupIso₄) y
      ≡ fun (fst (Hⁿ-Sⁿ≅ℤ 3)) (fst (invEq (fst (SP.sphereProductGroupEquiv 4 4 (S₊ 4))) y))
  cupIso₄-fun y = refl

-- Keep cupIso₄ folded: rewrite with its forward formula instead of unfolding.
opaque
  cupIso₄-θ : fun (fst cupIso₄)
      (fst (fst (SP.sphereProductGroupEquiv 4 4 (S₊ 4)))
        (gen₄ , 0ₕ {A = S₊ 4} 8)) ≡ 1
  cupIso₄-θ = cupIso₄-fun _
    ∙ cong (λ (p : fst (DirProd (coHomGr 4 (S₊ 4)) (coHomGr 8 (S₊ 4)))) → fun (fst (Hⁿ-Sⁿ≅ℤ 3)) (fst p))
        (retEq (fst (SP.sphereProductGroupEquiv 4 4 (S₊ 4))) (gen₄ , 0ₕ {A = S₊ 4} 8))
    ∙ HⁿSⁿ-gen 3

-- Keep cupIso₄ folded while mapping the concrete cup equality.
opaque
  cupIso₄-⌣ : fun (fst cupIso₄)
    (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4}
      H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ) ≡ 1
  cupIso₄-⌣ =
    cong (fun (fst cupIso₄))
      (comm44 H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ
        ∙ sym (rUnitₕ 8 (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4}
            H⁴-S⁴×S⁴-genᵣ H⁴-S⁴×S⁴-genₗ))
        ∙ sym θ-at-gen)
    ∙ cupIso₄-θ

opaque
  cup-generator-abs : (φ : GroupIso (coHomGr 8 (S₊ 4 × S₊ 4)) ℤGroup)
    → abs (fun (fst φ) (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4}
        H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ)) ≡ 1
  cup-generator-abs φ = ⊎→abs (fun (fst φ) (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4}
        H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ)) 1
    (groupEquivPresGen (coHomGr 8 (S₊ 4 × S₊ 4)) (GroupIso→GroupEquiv cupIso₄)
      (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4} H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ) (inl cupIso₄-⌣)
      (GroupIso→GroupEquiv φ))

-- Keep the recursively constructed stock isomorphism out of conversion
-- on the concrete cup representative. Its formula is checked on a variable.
opaque
  stockCupIso₄ : GroupIso (coHomGr 8 (S₊ 4 × S₊ 4)) ℤGroup
  stockCupIso₄ = Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ 3 3

  stockCupIso₄-fun : (z : coHom 8 (S₊ 4 × S₊ 4))
    → fun (fst stockCupIso₄) z ≡ fun (fst (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ 3 3)) z
  stockCupIso₄-fun z = refl

opaque
  stock-cup-generator-abs :
    abs (fun (fst (Hⁿ⁺ᵐ-Sⁿ×Sᵐ≅ℤ 3 3))
      (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4} H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ)) ≡ 1
  stock-cup-generator-abs =
    sym (cong abs (stockCupIso₄-fun
      (_⌣_ {A = S₊ 4 × S₊ 4} {n = 4} {m = 4} H⁴-S⁴×S⁴-genₗ H⁴-S⁴×S⁴-genᵣ)))
    ∙ cup-generator-abs stockCupIso₄

private
  Pushout⋁↪fold⋁ : (A : Pointed₀) → Type
  Pushout⋁↪fold⋁ A = Pushout {A = A ⋁ A} ⋁↪ fold⋁

  coFibW₄≃coFibJoin : Pushout W₄ (λ _ → tt) ≃ cofibW (S₊ 3) (S₊ 3) north north
  coFibW₄≃coFibJoin = pushoutEquiv W₄ (λ _ → tt) joinTo⋁ (λ _ → tt)
    (isoToEquiv (invIso (IsoSphereJoin 3 3))) (idEquiv _) (idEquiv _) refl refl

  Pushout-coFibW₄-fold⋁≃Pushout⋁↪fold⋁ :
    Pushout {B = Pushout W₄ (λ _ → tt)} inl fold⋁ ≃ Pushout⋁↪fold⋁ (S₊∙ 4)
  Pushout-coFibW₄-fold⋁≃Pushout⋁↪fold⋁ = pushoutEquiv inl _ ⋁↪ fold⋁
    (idEquiv _)
    (compEquiv coFibW₄≃coFibJoin
      (isoToEquiv (invIso (Iso-Susp×Susp-cofibJoinTo⋁ (S₊ 3) (S₊ 3) north north))))
    (idEquiv _)
    (Susp×Susp→cofibW≡ (S₊ 3) (S₊ 3) north north) refl

-- Some abbreviations
private
  inl' : S₊ 4 × S₊ 4 → Pushout⋁↪fold⋁ (S₊∙ 4)
  inl' = inl

  qHom : GroupHom (coHomGr 8 (Pushout⋁↪fold⋁ (S₊∙ 4)))
                  (coHomGr 8 (S₊ 4 × S₊ 4))
  qHom = coHomMorph 8 inl'

  qHomGen : (n : ℕ) →
         GroupHom (coHomGr n (Pushout⋁↪fold⋁ (S₊∙ 4)))
                  (coHomGr n (S₊ 4 × S₊ 4))
  qHomGen n = coHomMorph n inl'

-- The type C and generators α, β in dimensions 4 and 8.
-- Recall, the goal is to prove that α ⌣ α = ±2 β
  CHopf : Type
  CHopf = HopfInvariantPush 2 fold∘W₄

  Hopfαfold∘W₄ = Hopfα 2 (fold∘W₄ , refl)
  Hopfβfold∘W₄ = Hopfβ 2 (fold∘W₄ , refl)

-- Rewriting CHopf as our favourite pushout
-- S⁴×S⁴ ← S⁴∨S⁴ → S⁴
  CHopfIso : Iso CHopf (Pushout⋁↪fold⋁ (S₊∙ 4))
  CHopfIso =
    compIso (invIso (equivToIso
      (compEquiv (compEquiv pushoutSwitchEquiv
        (isoToEquiv (PushoutDistr.PushoutDistrIso fold⋁ W₄ λ _ → tt)))
            pushoutSwitchEquiv)))
            (equivToIso Pushout-coFibW₄-fold⋁≃Pushout⋁↪fold⋁)

-- Cohomology group version of the Iso
  coHomCHopfIso : (n : ℕ)
    → GroupIso (coHomGr n CHopf) (coHomGr n (Pushout⋁↪fold⋁ (S₊∙ 4)))
  coHomCHopfIso n = invGroupIso (coHomIso n CHopfIso)


-- We instantiate Mayer-Vietoris for the pushout
module MV-⋁↪-fold⋁ = MV _ _ (S₊∙ 4 ⋁ S₊∙ 4) ⋁↪ fold⋁

-- This gives us an iso H⁸(S⁴×S⁴ ← S⁴∨S⁴ → S⁴) ≅ H⁸(S⁴×S⁴)
isEquiv-qHom : GroupEquiv (coHomGr 8 (Pushout⋁↪fold⋁ (S₊∙ 4)))
                (coHomGr 8 (S₊ 4 × S₊ 4))
fst (fst isEquiv-qHom) = qHom .fst
snd (fst isEquiv-qHom) =
  subst isEquiv
    (funExt (sElim (λ _ → isSetPathImplicit) (λ _ → refl)))
    (×UnitEquiv (isoToPath
      (invIso
        (fst (Hⁿ-Sᵐ≅0 7 3 λ p → snotz (cong (predℕ ∘ predℕ ∘ predℕ) p)))))
           _ isEquiv-i)
  where
  ×UnitEquiv : {A B C : Type}
         → Unit ≡ C
         → (f : A → B × C)
         → isEquiv f
         → isEquiv (fst ∘ f)
  ×UnitEquiv {A = A} {B = B} =
    J (λ C _ → (f : A → B × C) → isEquiv f → isEquiv (fst ∘ f))
      λ f eq → record { equiv-proof =
        λ b → ((fst (fst (equiv-proof eq (b , tt))))
          , cong fst (fst (equiv-proof eq (b , tt)) .snd))
          , λ y → ΣPathP ((cong fst (equiv-proof eq (b , tt)
                                      .snd ((fst y)
            , ΣPathP ((snd y) , refl))))
            , λ i j → equiv-proof eq (b , tt) .snd ((fst y)
            , ΣPathP ((snd y) , refl)) i .snd j .fst) }

  isEquiv-i : isEquiv (fst (MV-⋁↪-fold⋁.i 8))
  isEquiv-i =
    SES→isEquiv
      (isContr→≡UnitGroup
        (isOfHLevelRetractFromIso 0
          (compIso
            (fst (Hⁿ-⋁ (S₊∙ 4) (S₊∙ 4) 6))
            (compIso
              (prodIso (fst (Hⁿ-Sᵐ≅0 6 3 λ p → snotz (cong (predℕ ∘ predℕ ∘ predℕ) p)))
                       (fst (Hⁿ-Sᵐ≅0 6 3 λ p → snotz (cong (predℕ ∘ predℕ ∘ predℕ) p))))
              rUnit×Iso))
          isContrUnit))
      ((isContr→≡UnitGroup
        (isOfHLevelRetractFromIso 0
          (compIso
            (fst (Hⁿ-⋁ (S₊∙ 4) (S₊∙ 4) 7))
            (compIso
              (prodIso (fst (Hⁿ-Sᵐ≅0 7 3 λ p → snotz (cong (predℕ ∘ predℕ ∘ predℕ) p)))
                       (fst (Hⁿ-Sᵐ≅0 7 3 λ p → snotz (cong (predℕ ∘ predℕ ∘ predℕ) p))))
              rUnit×Iso))
          isContrUnit)))
      (MV-⋁↪-fold⋁.d 7)
      (MV-⋁↪-fold⋁.i 8)
      (MV-⋁↪-fold⋁.Δ 8)
      (MV-⋁↪-fold⋁.Ker-i⊂Im-d 7)
      (MV-⋁↪-fold⋁.Ker-Δ⊂Im-i 8)
snd isEquiv-qHom = qHom .snd


-- The goal now is reducing α ⌣ α = ±2 β to gₗ ⌣ gᵣ = e for
-- gₗ, gᵣ generators of H⁸(S⁴×S⁴) ≅ ℤ × ℤ and e generator of
-- H⁸(S⁴×S⁴) ≅ ℤ. This essentially just elementary linear algebra at
-- this point. We do it for an arbitrary (well-behaved) iso
-- H⁸(S⁴×S⁴) ≅ ℤ in order to speed up type checking.
module WhiteheadNumLem
  (is : GroupIso (coHomGr 8 (S₊ 4 × S₊ 4)) ℤGroup)
  (isEq : (fun (fst is) (H⁴-S⁴×S⁴-genₗ ⌣ H⁴-S⁴×S⁴-genᵣ) ≡ 1)) where

  x = H⁴-S⁴×S⁴-genₗ
  y = H⁴-S⁴×S⁴-genᵣ

  α = Hopfαfold∘W₄
  β = Hopfβfold∘W₄

  α' : coHom 4 (Pushout⋁↪fold⋁ (S₊∙ 4))
  α' = fun (fst (coHomCHopfIso 4)) α

  β' : coHom 8 (Pushout⋁↪fold⋁ (S₊∙ 4))
  β' = fun (fst (coHomCHopfIso 8)) β

  rewriteEquation :
       (α' ⌣ α' ≡ β' +ₕ β') ⊎ (α' ⌣ α' ≡ -ₕ (β' +ₕ β'))
    → (α ⌣ α ≡ β +ₕ β) ⊎ (α ⌣ α ≡ -ₕ (β +ₕ β))
  rewriteEquation (inl x) =
    inl ((λ i → ret (fst (coHomCHopfIso 4)) α (~ i)
               ⌣ ret (fst (coHomCHopfIso 4)) α (~ i))
       ∙∙ cong (inv (fst (coHomCHopfIso 8))) x
       ∙∙ ret (fst (coHomCHopfIso 8)) (β +ₕ β))
  rewriteEquation (inr x) =
    inr ((λ i → ret (fst (coHomCHopfIso 4)) α (~ i)
               ⌣ ret (fst (coHomCHopfIso 4)) α (~ i))
      ∙∙ cong (inv (fst (coHomCHopfIso 8))) x
      ∙∙ ret (fst (coHomCHopfIso 8))
           (-ₕ (β +ₕ β)))

  rewriteEquation2 : (qHom .fst β' ≡  x ⌣ y) ⊎ (qHom .fst β' ≡  -ₕ (x ⌣ y))
  rewriteEquation2 =
    ⊎rec
      (λ p → inl (sym (ret (fst is) (qHom .fst β'))
                ∙∙ cong (inv (fst is)) (p ∙ sym isEq)
                ∙∙ ret (fst is) (x ⌣ y)))
      (λ p → inr (sym (ret (fst is) (qHom .fst β'))
               ∙∙ cong (inv (fst is))
                    (p ∙ sym (cong (GroupStr.inv (snd ℤGroup)) isEq))
               ∙∙ (presinv (invGroupIso is .snd) (fun (fst is) (x ⌣ y))
                 ∙ cong -ₕ_ (ret (fst is) (x ⌣ y)))))
      eqs
    where
    grIso : GroupEquiv (coHomGr 8 (HopfInvariantPush 2 fold∘W₄)) ℤGroup
    grIso = compGroupEquiv (GroupIso→GroupEquiv (coHomCHopfIso 8))
          (compGroupEquiv
            isEquiv-qHom
            (GroupIso→GroupEquiv is))

    eqs : (fst (fst grIso) β ≡ 1) ⊎ (fst (fst grIso) β ≡ -1)
    eqs = groupEquivPresGen _ (GroupIso→GroupEquiv (Hopfβ-Iso 2 (fold∘W₄ , refl)))
          β (inl (Hopfβ↦1 2 (fold∘W₄ , refl))) grIso

  qpres⌣ : (x y : coHom 4 _)
    → fst qHom (x ⌣ y) ≡ fst (qHomGen 4) x ⌣ fst (qHomGen 4) y
  qpres⌣ = sElim2 (λ _ _ → isSetPathImplicit) λ _ _ → refl

  α'↦x+y : fst (qHomGen 4) α' ≡ x +ₕ y
  α'↦x+y = lem ((coHomFun 4 (inv CHopfIso) α)) refl
    where
    lem : (x' : coHom 4 (Pushout⋁↪fold⋁ (S₊∙ 4)))
        → coHomFun 4 inr x' ≡ ∣ ∣_∣ ∣₂
        → fst (qHomGen 4) x' ≡ x +ₕ y
    lem = sElim (λ _ → isSetΠ λ _ → isSetPathImplicit)
      λ f p → Cubical.HITs.PropositionalTruncation.rec
        (squash₂ _ _)
        (λ r → cong ∣_∣₂ (funExt (uncurry
          (wedgeconFun 3 3 (λ _ _ → isOfHLevelPath 8
              (isOfHLevelPlus' {n = 2} 6 (isOfHLevelTrunc 6)) _ _)
            (λ x → cong f (push (inr x)) ∙∙ funExt⁻ r x ∙∙ refl)
            ((λ x → cong f (push (inl x)) ∙∙ funExt⁻ r x ∙∙ sym (rUnitₖ 4 ∣ x ∣ₕ)))
            (cong (_∙∙ funExt⁻ r north ∙∙ refl)
              (cong (cong f) λ j i → push (push tt j) i))))))
        (fun PathIdTrunc₀Iso p)


  mainEq : ((fst qHom) (α' ⌣ α') ≡ qHom .fst (β' +ₕ β'))
         ⊎ ((fst qHom) (α' ⌣ α') ≡ qHom .fst (-ₕ (β' +ₕ β')))
  mainEq =
    ⊎rec
      (λ id → inl (lem₁ ∙ lem₂
                  ∙ cong (λ x → x +ₕ x) (sym id)
                  ∙ sym (pres· (snd qHom) β' β')))
      (λ id → inr (lem₁ ∙ lem₂
                 ∙ ((sym (distLem (x ⌣ y))
                 ∙ cong -ₕ_ (cong (λ x → x +ₕ x) (sym id)))
                 ∙ cong (-ₕ_) (pres· (snd qHom) β' β'))
                 ∙ sym (presinv (snd qHom) (β' +ₕ β'))))
      rewriteEquation2
    where
    triv⌣ : (a : S₊ 3)
      → cong₂ (_⌣ₖ_ {n = 4} {m = 4}) (cong ∣_∣ₕ (merid a)) (cong ∣_∣ₕ (merid a))
       ≡ λ _ → ∣ north ∣ₕ
    triv⌣ a =
      cong₂Funct (_⌣ₖ_ {n = 4} {m = 4})
        (cong ∣_∣ₕ (merid a)) (cong ∣_∣ₕ (merid a))
        ∙ sym (rUnit λ j → _⌣ₖ_ {n = 4} {m = 4} ∣ merid a j ∣ₕ ∣ north ∣)
        ∙ (λ i j → ⌣ₖ-0ₖ 4 4 ∣ merid a j ∣ₕ i)

    distLem : (x : coHom 8 (S₊ 4 × S₊ 4)) → -ₕ ((-ₕ x) +ₕ (-ₕ x)) ≡ x +ₕ x
    distLem =
      sElim (λ _ → isSetPathImplicit)
        λ f → cong ∣_∣₂ (funExt λ x → cong -ₖ_ (sym (-distrₖ 8 (f x) (f x)))
                       ∙ -ₖ^2  (f x +ₖ f x))

    x⌣x≡0 : x ⌣ x ≡ 0ₕ 8
    x⌣x≡0 =
      cong ∣_∣₂
       (funExt (uncurry λ { north y → refl
                          ; south y → refl
                          ; (merid a i) y j → triv⌣ a j i}))

    y⌣y≡0 : y ⌣ y ≡ 0ₕ 8
    y⌣y≡0 =
      cong ∣_∣₂
       (funExt (uncurry λ { x north → refl
                          ; x south → refl
                          ; x (merid a i) j → triv⌣ a j i}))

    y⌣x≡x⌣y : y ⌣ x ≡ x ⌣ y
    y⌣x≡x⌣y = comm44 y x

    lem₂ : (x +ₕ y) ⌣ (x +ₕ y) ≡ (x ⌣ y) +ₕ (x ⌣ y)
    lem₂ =
     (x +ₕ y) ⌣ (x +ₕ y)                       ≡⟨ leftDistr-⌣ 4 4 (x +ₕ y) x y ⟩
     ((x +ₕ y) ⌣ x) +ₕ ((x +ₕ y) ⌣ y)          ≡⟨ cong₂ _+ₕ_ (rightDistr-⌣ 4 4 x y x) (rightDistr-⌣ 4 4 x y y) ⟩
     ((x ⌣ x +ₕ y ⌣ x)) +ₕ (x ⌣ y +ₕ y ⌣ y)    ≡⟨ cong₂ _+ₕ_ (cong (_+ₕ y ⌣ x) x⌣x≡0 ∙ lUnitₕ 8 (y ⌣ x))
                                                             (cong (x ⌣ y +ₕ_) y⌣y≡0 ∙ rUnitₕ 8 (x ⌣ y)) ⟩
     y ⌣ x +ₕ x ⌣ y                            ≡⟨ cong (_+ₕ (x ⌣ y)) y⌣x≡x⌣y ⟩
     ((x ⌣ y) +ₕ (x ⌣ y)) ∎

    lem₁ : (fst qHom) (α' ⌣ α') ≡ (x +ₕ y) ⌣ (x +ₕ y)
    lem₁ =
     fst qHom (α' ⌣ α')                        ≡⟨ refl ⟩
     fst (qHomGen 4) α' ⌣ fst (qHomGen 4) α'   ≡⟨ cong (λ x → x ⌣ x) α'↦x+y ⟩
     ((x +ₕ y) ⌣ (x +ₕ y)) ∎

  main⊎ : (HopfInvariant 2 (fold∘W₄ , refl) ≡ 2)
        ⊎ (HopfInvariant 2 (fold∘W₄ , refl) ≡ -2)
  main⊎ =
    ⊎rec (λ p → inl (lem₁
                   ∙ cong (fun (fst (Hopfβ-Iso 2 (fold∘W₄ , refl)))) p
                   ∙ pres· (Hopfβ-Iso 2 (fold∘W₄ , refl) .snd) β β
                   ∙ cong (λ x → x + x) (Hopfβ↦1 2 (fold∘W₄ , refl))))
         (λ p → inr (lem₁
                   ∙ cong (fun (fst (Hopfβ-Iso 2 (fold∘W₄ , refl)))) p
                   ∙ presinv (Hopfβ-Iso 2 (fold∘W₄ , refl) .snd) (β +ₕ β)
                   ∙ cong (GroupStr.inv (snd ℤGroup))
                          (pres· (Hopfβ-Iso 2 (fold∘W₄ , refl) .snd) β β
                         ∙ cong (λ x → x + x) (Hopfβ↦1 2 (fold∘W₄ , refl)))))
         lem₂
    where
    lem₁ : HopfInvariant 2 (fold∘W₄ , refl)
       ≡ fun (fst (Hopfβ-Iso 2 (fold∘W₄ , refl))) (α ⌣ α)
    lem₁ =
      cong (fun (fst (Hopfβ-Iso 2 (fold∘W₄ , refl)))) (transportRefl (α ⌣ α))

    lem₂ : (α ⌣ α ≡ β +ₕ β) ⊎ (α ⌣ α ≡ -ₕ (β +ₕ β))
    lem₂ =
      rewriteEquation
      (⊎rec (λ p → inl (sym (retEq (fst isEquiv-qHom) (α' ⌣ α'))
                              ∙∙ cong (invEq (fst isEquiv-qHom)) p
                              ∙∙ retEq (fst isEquiv-qHom) (β' +ₕ β')))
             (λ p → inr ((sym (retEq (fst isEquiv-qHom) (α' ⌣ α'))
                       ∙∙ cong (invEq (fst isEquiv-qHom)) p
                       ∙∙ retEq (fst isEquiv-qHom) (-ₕ (β' +ₕ β')))))
             mainEq)

  main : abs (HopfInvariant 2 (fold∘W₄ , refl)) ≡ 2
  main = ⊎→abs _ 2 main⊎

-- Instantiate with the θ-normalized isomorphism; no stock orientation is assumed.
Whitehead-fold-Hopf-abs≡2 : abs (HopfInvariant 2 (fold∘W₄ , refl)) ≡ 2
Whitehead-fold-Hopf-abs≡2 = WhiteheadNumLem.main cupIso₄ cupIso₄-⌣

Whitehead-square₄-Hopf-abs≡2 :
  abs (HopfInvariant-π' 2
    [ ∣ idfun∙ (S₊∙ 4) ∣₂ ∣ ∣ idfun∙ (S₊∙ 4) ∣₂ ]π') ≡ 2
Whitehead-square₄-Hopf-abs≡2 =
  cong abs (cong (HopfInvariant-π' 2) Whitehead-square₄≡fold)
  ∙ Whitehead-fold-Hopf-abs≡2
