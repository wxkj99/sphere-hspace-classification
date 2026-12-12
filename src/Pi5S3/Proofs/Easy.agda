{-

Proofs of the "easy" postulates of Pi5S3.Sequence:

  π₃S⁴-trivial-proof, σ₄, π₅S⁴≅π₄S³-proof, isEquiv-η*-proof, π₄S⁵∨S²≅π₄S²-proof

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.Easy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Functions.Embedding
open import Cubical.Functions.Surjection

open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.S1
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Truncation as TR

open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base renaming (π to πΩ)
open import Cubical.Homotopy.Group.LES
open import Cubical.Homotopy.Group.Properties
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Homotopy.Group.Pi3S2
open import Cubical.Homotopy.HopfInvariant.HopfMap

open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact
open import Cubical.Algebra.Group.Instances.Unit

open import Pi5S3.Base
open import Pi5S3.Instance

open Iso
open GroupStr using (1g)
open IsGroupHom

------------------------------------------------------------------------
-- A1. π₃(S⁴) is trivial

π₃S⁴-trivial-proof : (x : π' 3 (𝕊 4)) → x ≡ 1g (snd (π 3 (𝕊 4)))
π₃S⁴-trivial-proof x =
  PT.rec (squash₂ _ _)
    (λ { (y , p) → sym p ∙ cong (fst (π'∘∙Hom 2 pt∙)) (isContr→isProp isContrπUnit y _)
                 ∙ pres1 (snd (π'∘∙Hom 2 pt∙)) })
    (connectedFun→π'Surj 2 pt∙
      (isConnectedPoint 4 (sphereConnected 4) north) x)
  where
  pt∙ : (Unit , tt) →∙ 𝕊 4
  pt∙ = (λ _ → north) , refl

  isContrπUnit : isContr (π' 3 (Unit , tt))
  isContrπUnit = ∣ const∙ (S₊∙ 3) (Unit , tt) ∣₂
    , ST.elim (λ _ → isSetPathImplicit)
        λ f → cong ∣_∣₂ (ΣPathP (refl , isProp→PathP (λ _ → isSetUnit _ _) _ _))

------------------------------------------------------------------------
-- A2. Freudenthal: π₄(S³) ≅ π₅(S⁴)

private
  SuspIso₄ : Iso (π' 4 (𝕊 3)) (π' 5 (𝕊 4))
  SuspIso₄ =
    compIso setTruncTrunc2Iso
     (compIso
       (connectedTruncIso 2 (suspMap {A = S₊∙ 3} 3) (isConnectedSuspMap 3 2))
       (invIso setTruncTrunc2Iso))

σ₄ : GroupEquiv (π 4 (𝕊 3)) (π 5 (𝕊 4))
fst (fst σ₄) = suspMapπ' 3
snd (fst σ₄) =
  subst isEquiv
    (funExt (ST.elim (λ _ → isSetPathImplicit) λ _ → refl))
    (isoToIsEquiv SuspIso₄)
snd σ₄ = snd (suspMapπ'Hom 3)

π₅S⁴≅π₄S³-proof : GroupEquiv (π 5 (𝕊 4)) (π 4 (𝕊 3))
π₅S⁴≅π₄S³-proof = invGroupEquiv σ₄

------------------------------------------------------------------------
-- A3. η_* : π₄(S³) → π₄(S²) is an equivalence

private
  TotalHopf∙ : Pointed₀
  TotalHopf∙ = Σ (S₊ 2) S¹Hopf , north , base

  transportGroupEquiv : ∀ {ℓ ℓ'} {A : Pointed ℓ} {B : Pointed ℓ'}
      (n : ℕ) (f : A →∙ B)
    → isEquiv (fst (πLES.A→B f n))
    → isEquiv (fst (π'∘∙Hom n f))
  transportGroupEquiv n f iseq =
    transport (λ i → isEquiv (fst (π∘∙A→B-PathP n f i))) iseq

  isEquivπ₄TotalHopf : isEquiv (fst (πLES.A→B TotalHopf→∙S² 3))
  isEquivπ₄TotalHopf =
    SES→isEquiv
      (isContr→≡UnitGroup
        (subst isContr (cong (πΩ 4) (sym IsoFiberTotalHopfS¹∙≡))
          (∣ refl ∣₂ , (ST.elim (λ _ → isSetPathImplicit)
            (λ p → cong ∣_∣₂
              (isOfHLevelSuc 4 (isOfHLevelSuc 3 isGroupoidS¹)
                _ _ _ _ _ _ _ _ refl p))))))
      (isContr→≡UnitGroup
        (subst isContr (cong (πΩ 3) (sym IsoFiberTotalHopfS¹∙≡))
          (∣ refl ∣₂ , (ST.elim (λ _ → isSetPathImplicit)
            (λ p → cong ∣_∣₂
              (isOfHLevelSuc 3 isGroupoidS¹ _ _ _ _ _ _ refl p))))))
      (πLES.fib→A TotalHopf→∙S² 3)
      (πLES.A→B TotalHopf→∙S² 3)
      (πLES.B→fib TotalHopf→∙S² 2)
      (πLES.Ker-A→B⊂Im-fib→A TotalHopf→∙S² 3)
      (πLES.Ker-B→fib⊂Im-A→B TotalHopf→∙S² 2)

  e∙ : S₊∙ 3 ≃∙ TotalHopf∙
  e∙ = isoToEquiv (invIso (compIso hopfS¹.IsoTotalSpaceJoin (IsoSphereJoin 1 1)))
     , refl

  HopfMap≡ : HopfMap ≡ TotalHopf→∙S² ∘∙ ≃∙map e∙
  HopfMap≡ = hopfMap≡HopfMap' ∙ ΣPathP (refl , rUnit refl)

  η*≡ : fst (π'∘∙Hom 3 η)
      ≡ fst (π'∘∙Hom 3 TotalHopf→∙S²) ∘ π'eqFun 3 e∙
  η*≡ = funExt (ST.elim (λ _ → isSetPathImplicit)
    λ f → cong ∣_∣₂ (cong (_∘∙ f) HopfMap≡
                   ∙ ∘∙-assoc TotalHopf→∙S² (≃∙map e∙) f))

isEquiv-η*-proof : isEquiv (fst (π'∘∙Hom 3 η))
isEquiv-η*-proof =
  subst isEquiv (sym η*≡)
    (compEquiv (_ , π'eqFunIsEquiv 3 e∙)
               (_ , transportGroupEquiv 3 TotalHopf→∙S² isEquivπ₄TotalHopf) .snd)

------------------------------------------------------------------------
-- A4. π₄(S⁵ ∨ S²) ≅ π₄(S²)

private
  inr∙ : 𝕊 2 →∙ (𝕊 5 ⋁∙ₗ 𝕊 2)
  inr∙ = inr , sym (push tt)

  proj : 𝕊 5 ⋁ 𝕊 2 → S₊ 2
  proj (inl x) = north
  proj (inr x) = x
  proj (push a i) = north

  proj∙ : (𝕊 5 ⋁∙ₗ 𝕊 2) →∙ 𝕊 2
  proj∙ = proj , refl

  proj∘inr : proj∙ ∘∙ inr∙ ≡ idfun∙ _
  proj∘inr = ΣPathP (refl , sym (rUnit refl))

  proj*inr* : (x : π' 4 (𝕊 2))
    → fst (π'∘∙Hom 3 proj∙) (fst (π'∘∙Hom 3 inr∙) x) ≡ x
  proj*inr* = ST.elim (λ _ → isSetPathImplicit)
    λ f → cong ∣_∣₂ (sym (∘∙-assoc proj∙ inr∙ f)
                   ∙ cong (_∘∙ f) proj∘inr
                   ∙ ∘∙-idʳ f)

  inr*-surj : isSurjective (π'∘∙Hom 3 inr∙)
  inr*-surj = connectedFun→π'Surj 3 inr∙
    (inrConnected 5 (λ _ → north) (λ _ → north)
      (isConnectedPoint 5 (sphereConnected 5) north))

  proj*-inj : (x y : π' 4 (𝕊 5 ⋁∙ₗ 𝕊 2))
    → fst (π'∘∙Hom 3 proj∙) x ≡ fst (π'∘∙Hom 3 proj∙) y → x ≡ y
  proj*-inj x y p =
    PT.rec2 (squash₂ _ _)
      (λ { (x' , q) (y' , r) →
           sym q
         ∙ cong (fst (π'∘∙Hom 3 inr∙))
             (sym (proj*inr* x')
             ∙ cong (fst (π'∘∙Hom 3 proj∙)) q ∙ p
             ∙ sym (cong (fst (π'∘∙Hom 3 proj∙)) r)
             ∙ proj*inr* y')
         ∙ r })
      (inr*-surj x) (inr*-surj y)

π₄S⁵∨S²≅π₄S²-proof : GroupEquiv (π 4 (𝕊 5 ⋁∙ₗ 𝕊 2)) (π 4 (𝕊 2))
fst (fst π₄S⁵∨S²≅π₄S²-proof) = fst (π'∘∙Hom 3 proj∙)
snd (fst π₄S⁵∨S²≅π₄S²-proof) =
  isEmbedding×isSurjection→isEquiv
    ( injEmbedding squash₂ (λ {x} {y} → proj*-inj x y)
    , λ y → ∣ fst (π'∘∙Hom 3 inr∙) y , proj*inr* y ∣₁)
snd π₄S⁵∨S²≅π₄S²-proof = snd (π'∘∙Hom 3 proj∙)
