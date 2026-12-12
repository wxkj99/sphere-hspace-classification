-- Upstream: aljungstrom/cubical, branch silly_steen (commit date 2026-10-07).
-- Source: Cubical/HITs/RPn/Base.agda
-- Adapted to our library version.
{-# OPTIONS --safe #-}
module LW.Compat.RPn where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous

open import Cubical.Relation.Nullary

open import Cubical.Functions.Bundle

open import Cubical.Foundations.SIP
open import Cubical.Structures.Pointed
open import Cubical.Structures.TypeEqvTo

open import Cubical.Data.Bool hiding (elim ; Bool*)
open import LW.Compat.Bool
open import Cubical.HITs.RPn.Base
open import Cubical.Data.Nat hiding (elim)
open import Cubical.Data.NatMinusOne
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ hiding (elim)
open import Cubical.Data.Sum as ⊎ hiding (elim)

open import Cubical.HITs.PropositionalTruncation as PropTrunc hiding (elim)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.Join hiding (elim)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Pushout.Flattening

private
  variable
    ℓ ℓ' ℓ'' : Level
    A : Type ℓ

RP∞ = 2-EltType₀

ua-2-EltType₀ : (X Y : RP∞) → fst X ≃ fst Y → X ≡ Y
ua-2-EltType₀ X Y p = Σ≡Prop (λ _ → squash₁) (ua p)

2-EltType₀→Prop : {B : RP∞ → Type ℓ}
  → ((x : _) → isProp (B x))
  → B Bool*
  → (x : _) → B x
2-EltType₀→Prop {B = B} p b =
  uncurry λ X → PropTrunc.elim (λ _ → p _)
    λ x → subst B (ua-2-EltType₀ Bool* (X , ∣ x ∣₁) (invEquiv x)) b

-- properties of RP∞
≡RP∞-charac : (X Y : RP∞) → Iso (fst X ≡ fst Y) (X ≡ Y)
Iso.fun (≡RP∞-charac X Y) p = Σ≡Prop (λ _ → squash₁) p
Iso.inv (≡RP∞-charac X Y) = cong fst
Iso.sec (≡RP∞-charac X Y) p =
  ΣSquareSet (λ _ → isProp→isSet squash₁) λ _ i → p i .fst
Iso.ret (≡RP∞-charac X Y) p = refl

isGroupoidRP∞ : isGroupoid RP∞
isGroupoidRP∞ =
 uncurry λ X → PropTrunc.elim (λ _ → isPropΠ λ _ → isPropIsSet)
  (EquivJ (λ X x → (b : RP∞) → isSet (Path RP∞ (X , ∣ x ∣₁) b))
    (uncurry λ Y → PropTrunc.elim (λ _ → isPropIsSet)
      (EquivJ (λ Y x → isSet (Path RP∞ (Bool , ∣ idEquiv Bool ∣₁) (Y , ∣ x ∣₁)))
        (isOfHLevelRetractFromIso 2
          (compIso (invIso (≡RP∞-charac Bool* Bool*))
            (compIso (equivToIso univalence) Bool≃Charac)) isSetBool))))

-- direct construction of involution for two element types
notRP∞Equiv : (X : RP∞) → Σ[ e ∈ (fst X ≃ fst X) ] ¬ e ≡ idEquiv (fst X)
notRP∞Equiv =
  2-EltType₀→Prop isPropNegRP∞
    (notEquiv , (λ p → true≢false (funExt⁻ (cong fst p) false)))
  where
  isPropNegBool : isProp (Σ[ e ∈ (Bool ≃ Bool) ] ¬ e ≡ idEquiv Bool)
  isPropNegBool = isContr→isProp help
    where
    help : isContr (Σ[ e ∈ (Bool ≃ Bool) ] ¬ e ≡ idEquiv Bool)
    fst help = notEquiv , (λ p → true≢false (funExt⁻ (cong fst p) false))
    snd help (e , g) =
      Σ≡Prop (λ _ → isProp¬ _)
        (⊎.rec (λ p → ⊥.rec (g (sym (Iso.ret Bool≃Charac e)
                      ∙ cong (Iso.inv Bool≃Charac) p)))
                (λ p → sym (cong (Iso.inv Bool≃Charac) p)
                          ∙ (Iso.ret Bool≃Charac e))
                (dichotomyBool (fst e true)))

  isPropNegRP∞ : (X : RP∞) → isProp (Σ[ e ∈ (fst X ≃ fst X) ] ¬ e ≡ idEquiv (fst X))
  isPropNegRP∞ = 2-EltType₀→Prop (λ _ → isPropIsProp) isPropNegBool

notRP∞ : (X : RP∞) → fst X → fst X
notRP∞ X = fst (fst (notRP∞Equiv X))

notRP∞-notConst : (X : RP∞) → ¬ ((x : fst X) → notRP∞ X x ≡ x)
notRP∞-notConst =
  uncurry λ X → PropTrunc.elim (λ _ → isProp¬ _)
    (EquivJ (λ X x → ¬ ((x₁ : X) → notRP∞ (X , ∣ x ∣₁) x₁ ≡ x₁))
      λ p → true≢false (p false))

-- alternative definition of RP∞, useful to get strict
-- computation rules
is2Type : (ℓ' : Level) (X : Type) → Type (ℓ-suc ℓ')
is2Type ℓ' X =
  Σ[ neg ∈ (X → X) ]
    (¬ ((x : X) → neg x ≡ x)) × (((B : X → Type ℓ')
      → Σ[ elim ∈ ((x : X) (a : B x) (a' : B (neg x)) → (x : _) → B x) ]
         ((x : X) (a : B x) (a' : B (neg x))
           → (elim x a a' x ≡ a) × (elim x a a' (neg x) ≡ a'))))

isRP∞ : (ℓ : Level) → (X : Type) → Type (ℓ-suc ℓ)
isRP∞ ℓ X = is2Type ℓ X × ∥ X ∥₁

RP∞' : (ℓ : Level) → Type (ℓ-suc ℓ)
RP∞' ℓ = Σ[ X ∈ Type ] isRP∞ ℓ X

module RP∞'-fields {ℓ} (I : RP∞' ℓ) where
  notRP∞' = snd I .fst .fst
  elimRP∞' : {B : fst I → Type ℓ} → _
  elimRP∞' {B = B} = snd I .fst .snd .snd B .fst
  elimRP∞'β : {B : fst I → Type ℓ} → _
  elimRP∞'β {B = B} = snd I .fst .snd .snd B .snd

isRP∞→≃Bool : (ℓ : Level) (X : Type) → is2Type ℓ X → X → X ≃ Bool
isRP∞→≃Bool ℓ X f x = compEquiv (isoToEquiv (theIs f x)) (invEquiv LiftEquiv)
  where
  module _ (f : is2Type ℓ X) (x : X) where
    help : X → Lift ℓ Bool
    help = fst (f .snd .snd (λ _ → Lift ℓ Bool)) x (lift true)
      (lift false)

    LiftB→X : Lift ℓ Bool → X
    LiftB→X (lift false) = fst f x
    LiftB→X (lift true) = x

    theIs : Iso X (Lift ℓ Bool)
    Iso.fun theIs = help
    Iso.inv theIs = LiftB→X
    Iso.sec theIs (lift false) =
      f .snd .snd (λ _ → Lift ℓ Bool) .snd x (lift true) (lift false) .snd
    Iso.sec theIs (lift true) =
      f .snd .snd (λ _ → Lift ℓ Bool) .snd x (lift true) (lift false) .fst
    Iso.ret theIs x' = cong (invEq (LiftEquiv {ℓ' = ℓ})) (liftEq x')
      where
      liftEq : (x' : X) → lift (LiftB→X (help x')) ≡ lift x'
      liftEq =  f .snd .snd _ .fst x
        (cong lift (cong LiftB→X
          (f .snd .snd (λ _ → Lift ℓ Bool) .snd x (lift true) (lift false) .fst)))
        (cong lift (cong LiftB→X (f .snd .snd (λ _ → Lift ℓ Bool) .snd
          x (lift true) (lift false) .snd)))

-- instances
is2TypeBool : (ℓ : Level) → is2Type ℓ Bool
fst (is2TypeBool ℓ) = not
fst (snd (is2TypeBool ℓ)) = notRP∞-notConst Bool*
fst (snd (snd (is2TypeBool ℓ)) B) = CasesBool
snd (snd (snd (is2TypeBool ℓ)) B) = CasesBoolβ

RP∞'∙ : (ℓ : Level) → RP∞' ℓ
RP∞'∙ ℓ = Bool , ((is2TypeBool ℓ) , ∣ true ∣₁)

isPropis2Type : ∀ {ℓ} (X : RP∞) → isProp (is2Type ℓ (fst X))
isPropis2Type {ℓ = ℓ} =
  2-EltType₀→Prop (λ _ → isPropIsProp) (isContr→isProp isContrIs2TypeBool)
  where
  isContrIs2TypeBool : isContr (is2Type ℓ Bool)
  fst isContrIs2TypeBool = is2TypeBool _
  snd isContrIs2TypeBool (f , (n , p)) =
    ΣPathP ((sym f≡not) , isProp→PathP (λ j → isProp× (isProp¬ _)
      (isPropΠ λ B
      → transport (λ k → isProp
        (Σ ((x : Bool) → B x → B (f≡not (~ j ∨ ~ k) x)
                       → (a : Bool) → B a)
         (λ elim₁ → (x : Bool) (a : B x) (a' : B (f≡not (~ j ∨ ~ k) x))
          → (elim₁ x a a' x ≡ a) × (elim₁ x a a' (f≡not (~ j ∨ ~ k) x) ≡ a'))))
              (isPr B))) _ _)
    where
    isPr : (B : Bool → Type ℓ) → isProp _
    isPr B (f , p) (g , q) i =
        (λ x a b y → id1 x a b y i)
      , (λ x a a' → id2 x a a' i)
      where
      id1 : (x : Bool) (a : _) (b : _) (y : Bool) → f x a b y ≡ g x a b y
      id1 false a b false = p false a b .fst  ∙∙ refl ∙∙ sym (q false a b .fst)
      id1 false a b true = p false a b .snd ∙∙ refl ∙∙ sym (q false a b .snd)
      id1 true a b false = p true a b .snd ∙∙ refl ∙∙ sym (q true a b .snd)
      id1 true a b true = p true a b .fst ∙∙ refl ∙∙ sym (q true a b .fst)

      id2 : (x : Bool) (a : B x) (a' : B (not x))
        → PathP (λ i → (id1 x a a' x i ≡ a) × (id1 x a a' (not x) i ≡ a'))
                 (p x a a') (q x a a')
      fst (id2 false a a' i) j =
        doubleCompPath-filler (fst (p false a a')) refl (sym (fst (q false a a'))) (~ j) i
      snd (id2 false a a' i) j =
        doubleCompPath-filler (snd (p false a a')) refl (sym (snd (q false a a'))) (~ j) i
      fst (id2 true a a' i) j =
        doubleCompPath-filler (fst (p true a a')) refl (sym (fst (q true a a'))) (~ j) i
      snd (id2 true a a' i) j =
        doubleCompPath-filler (snd (p true a a')) refl (sym (snd (q true a a'))) (~ j) i

    notConst : ¬ (f false ≡ f true)
    notConst r = true≢false (isContr→isProp isContrBool _ _)
      where
      Lift→ : ∀ {ℓ'} {A : Type} → Lift ℓ' A → A
      Lift→ (lift lower₁) = lower₁

      main : (x : _) → f false ≡ x → (z : Bool) → z ≡ f false
      main false ha x = cong (Lift→ {ℓ})
        (p (λ x → lift x ≡ lift (f false)) .fst false (cong lift (sym ha)) refl x)
      main true ha x = cong (Lift→ {ℓ})
        (p _ .fst true (cong lift (sym ha)) (cong lift (sym r)) x)

      isContrBool : isContr Bool
      isContrBool = (f false) , sym ∘ main (f false) refl

    lem : (y y' : Bool) → f true ≡ y → f false ≡ y' → (x : _) → f x ≡ not x
    lem false false p q = ⊥.rec (notConst (q ∙ sym p))
    lem false true p q = λ { false → q ; true → p}
    lem true false p q = ⊥.rec (n λ { false → q ; true → p})
    lem true true p q = ⊥.rec (notConst (q ∙ sym p))

    f≡not : f ≡ not
    f≡not = funExt (lem (f true) (f false) refl refl)

isPropIsRP∞ : ∀ (ℓ) (X : Type) → isProp (isRP∞ ℓ X)
isPropIsRP∞ ℓ X (totY , y) (totY' , y') =
  isPropΣ (isPropis2Type (X , PropTrunc.map (isRP∞→≃Bool ℓ X totY) y')) (λ _ → squash₁) _ _

-- The two definitions are equivalent
RP∞'≃RP∞ : (ℓ : Level) → RP∞' ℓ ≃ RP∞
RP∞'≃RP∞ ℓ =
  isoToEquiv
    (iso
     (λ X → fst X , PropTrunc.map (isRP∞→≃Bool ℓ (fst X) (snd X .fst)) (snd X .snd))
     (λ X → (fst X) , (PropTrunc.rec (isPropΣ (isPropis2Type X) (λ _ → squash₁))
       ((λ x → fst x , ∣ x .snd ∣₁)
       ∘ (≃Bool→isRP∞ ℓ (fst X))) (snd X)))
     (λ X → Σ≡Prop (λ _ → squash₁) refl)
     λ X → Σ≡Prop (isPropIsRP∞ ℓ) refl)
  where
  ≃Bool→isRP∞ : (ℓ : Level) (X : Type) → X ≃ Bool → is2Type ℓ X × X
  fst (≃Bool→isRP∞ ℓ X eq) = help eq
    where
    help : X ≃ Bool → is2Type ℓ X
    help = EquivJ (λ X _ → is2Type ℓ X) (is2TypeBool _)
  snd (≃Bool→isRP∞ ℓ X eq) = invEq eq true

isGroupoidRP∞' : ∀ {ℓ} → isGroupoid (RP∞' ℓ)
isGroupoidRP∞' = isOfHLevelRetractFromIso 3 (equivToIso (RP∞'≃RP∞ _)) isGroupoidRP∞

isContrSiglRP∞' : (ℓ : Level) → isContr (Σ[ I ∈ RP∞' ℓ ] fst I)
fst (isContrSiglRP∞' ℓ) = RP∞'∙ ℓ , true
snd (isContrSiglRP∞' ℓ) (I , i) = ΣPathP ((lem I i)
  , (toPathP λ j → transp (λ _ → fst I) j i))
  where
  lem : (I : RP∞' ℓ) (i : fst I) → RP∞'∙ ℓ ≡ I
  lem I i =
    Σ≡Prop (λ _ → isPropIsRP∞ _ _)
     (ua (invEquiv (isRP∞→≃Bool ℓ (fst I) (snd I .fst) i)))

-- J for RP∞'
module _ {ℓ ℓ' : Level} {B : (I : RP∞' ℓ) → fst I → Type ℓ'} (c : B (RP∞'∙ _) true) where
  private
    B* : Σ[ I ∈ RP∞' ℓ ] fst I → Type ℓ'
    B* (I , i) = B I i

    JRP∞'-c : (x : _) → B* x
    JRP∞'-c p = subst B* (isContrSiglRP∞' ℓ .snd p) c

  JRP∞' : (I : RP∞' ℓ) (i : fst I) → B I i
  JRP∞' I i = JRP∞'-c (I , i)

  JRP∞'∙ : JRP∞' (RP∞'∙ _) true ≡ c
  JRP∞'∙ = (λ i → subst B* (isProp→isSet (isContr→isProp (isContrSiglRP∞' ℓ)) _ _
    (isContrSiglRP∞' ℓ .snd (RP∞'∙ _ , true)) refl i) c) ∙ transportRefl c

≡RP∞'-charac : {ℓ : Level} (I J : RP∞' ℓ) → Iso (I ≡ J) (fst I ≃ fst J)
≡RP∞'-charac {ℓ} I J =
  (iso (λ p → pathToEquiv (cong fst p ))
       (λ p → Σ≡Prop (isPropIsRP∞ ℓ) (ua p))
       (λ p → Σ≡Prop (λ _ → isPropIsEquiv _)
                 (funExt λ a → transportRefl (fst p a)))
       λ p → ΣSquareSet (λ _ → isProp→isSet (isPropIsRP∞ ℓ _))
               (retEq univalence (cong fst p)))

-- EquivJ for RP'∞
module _ {ℓ ℓ' : Level} (I : RP∞' ℓ)
         {B : (J : RP∞' ℓ) → fst I ≃ fst J → Type ℓ'}
         (c : B I (idEquiv _)) where
  private
    isContrTot : isContr (Σ[ J ∈ RP∞' ℓ ] fst I ≃ fst J)
    isContrTot =
      isOfHLevelRetractFromIso 0
        (Σ-cong-iso-snd (λ J → invIso (≡RP∞'-charac I J))) (isContrSingl I)

    B* : Σ[ J ∈ RP∞' ℓ ] fst I ≃ fst J → Type _
    B* (J , e) = B J e

  EquivJRP∞' : (J : RP∞' ℓ) (i : fst I ≃ fst J) → B J i
  EquivJRP∞' J i =
    subst B* (isContr→isProp isContrTot (I , idEquiv (fst I)) (J , i)) c

  EquivJRP∞'-idEquiv : EquivJRP∞' I (idEquiv (fst I)) ≡ c
  EquivJRP∞'-idEquiv =
    (λ i → subst B* (isProp→isSet (isContr→isProp isContrTot) _ _
                     (isContr→isProp isContrTot
                       (I , idEquiv (fst I)) (I , idEquiv (fst I))) refl i) c)
   ∙ transportRefl c

-- prop elimination for RP∞'
module _  {ℓ ℓ'} {B : (I : RP∞' ℓ) → Type ℓ'}
  (pr : (x : _) → isProp (B x))
  (c : B (RP∞'∙ ℓ)) where
  private
    contr : (X : RP∞' ℓ) (x : fst X) → fst X ≡ Bool
    contr X x = ua (isRP∞→≃Bool _ (fst X) (snd X .fst) x)

    contr' : (X : RP∞' ℓ) (x : fst X) → X ≡ RP∞'∙ ℓ
    contr' X x = Σ≡Prop (λ x → isPropIsRP∞ _ x) (contr X x)

    inder : (X : RP∞' ℓ) (x : fst X) → B (RP∞'∙ ℓ) → B X
    inder X x = subst B (sym (contr' X x))

  RP∞'pt→Prop : (x : _) → B x
  RP∞'pt→Prop =
    uncurry λ X
    → uncurry λ 2t
    → PropTrunc.elim (λ _ → pr _)
        (λ x → inder (X , 2t , ∣ x ∣₁) x c)

RP∞'→SetRec : ∀ {ℓ} {A : Type ℓ} (s : isSet A) (X : RP∞' ℓ)
         → (f : fst X → A)
         → ((x : _) → f x ≡ f (RP∞'-fields.notRP∞' X x))
         → A
RP∞'→SetRec s = uncurry λ X
  → uncurry λ 2tx
  → elim→Set (λ _ → isSetΠ2 λ _ _ → s)
               (λ x f coh → f x)
               λ x → RP∞'-fields.elimRP∞' (X , 2tx , ∣ x ∣₁) x
                 (λ i f coh → f x)
                 λ i f coh → coh x i

RP∞'→SetRecβ :
  ∀ {ℓ} {A : Type ℓ} (s : isSet A) (X : _)
     (f : fst X → A)
     (h : (x : fst X) → f x ≡ f (RP∞'-fields.notRP∞' X x))
     (x : fst X)
     → RP∞'→SetRec s X f h ≡ f x
RP∞'→SetRecβ {A = A} s =
  uncurry λ X → uncurry
    λ 2x → PropTrunc.elim (λ _ → isPropΠ3 λ _ _ _ → s _ _)
      λ x f h → RP∞'-fields.elimRP∞' (X , 2x , ∣ x ∣₁) x
        refl (h x)

abstract
  notNotRP∞' : ∀ {ℓ} (X : RP∞' ℓ) (x : fst X)
    → RP∞'-fields.notRP∞' X (RP∞'-fields.notRP∞' X x) ≡ x
  notNotRP∞' = JRP∞' refl

-- understanding mapping spaces (I → J) where I, J : RP∞'
eval⊎≃ : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} → B ⊎ (A ≃ B) → A → B
eval⊎≃ (inl x) _ = x
eval⊎≃ (inr x) = fst x

eval⊎≃Equiv : ∀ {ℓ} (I J : RP∞' ℓ)
  → (fst J ⊎ (fst I ≃ fst J)) ≃ (fst I → fst J)
eval⊎≃Equiv {ℓ} I J = eval⊎≃ ,
  RP∞'pt→Prop {B = λ I → isEquiv {A = fst J ⊎ (fst I ≃ fst J)} eval⊎≃}
    (λ _ → isPropIsEquiv _)
    (isoToIsEquiv (invIso iso₂)) I
  where
  f₁ : (J : RP∞' ℓ) → Lift ℓ (fst J ⊎ (Bool ≃ fst J)) → _
  f₁ J = invEq LiftEquiv

  f₂ : (J : RP∞' ℓ) → fst J × fst J → Lift ℓ (fst J ⊎ (Bool ≃ fst J))
  f₂ J = uncurry λ j
   → RP∞'-fields.elimRP∞' J j
       (lift (inl j))
       (lift (inr (invEquiv (isRP∞→≃Bool _ (fst J) (snd J .fst) j))))

  βs : (J : RP∞' ℓ) → (j : fst J) → _
  βs J j = RP∞'-fields.elimRP∞'β J
    {B = λ _ → Lift ℓ (fst J ⊎ (Bool ≃ fst J))} j
    (lift (inl j))
    (lift (inr (invEquiv (isRP∞→≃Bool _ (fst J) (snd J .fst) j))))

  inr* : Bool ≃ Bool → Bool ⊎ (Bool ≃ Bool)
  inr* = inr

  iso₁ : Iso (fst J × fst J) (fst J ⊎ (Bool ≃ fst J))
  Iso.fun iso₁ = f₁ J ∘ (f₂ J)
  Iso.inv iso₁ f = Iso.fun ΠBool×Iso (eval⊎≃ f)
  Iso.sec iso₁ (inl j) =
    cong (invEq (LiftEquiv {ℓ' = ℓ})) (βs J j .fst)
  Iso.sec iso₁ (inr eq) =
    EquivJRP∞' (RP∞'∙ ℓ) {B = λ J eq
      → invEq LiftEquiv (f₂ J (ΠBool→× (fst eq))) ≡ inr eq}
      (cong inr* (Σ≡Prop (λ _ → isPropIsEquiv _)
        (funExt (CasesBool true refl refl)))) J eq
  Iso.ret iso₁ =
    uncurry (JRP∞' {B = λ J x → (y : fst J)
                → ΠBool→× (eval⊎≃ (f₁ J (f₂ J (x , y)))) ≡ (x , y)}
      (CasesBool true refl refl) J)

  iso₂ : Iso (Bool → fst J) (fst J ⊎ (Bool ≃ fst J))
  Iso.fun iso₂ = f₁ J ∘ f₂ J ∘ Iso.fun ΠBool×Iso
  Iso.inv iso₂ = eval⊎≃
  Iso.sec iso₂ x = Iso.sec iso₁ x
  Iso.ret iso₂ x =
    (sym (Iso.ret ΠBool×Iso (eval⊎≃ (f₁ J (f₂ J (x true , x false)))))
    ∙ cong (Iso.inv ΠBool×Iso) (Iso.ret iso₁ (x true , x false)))
    ∙ funExt (CasesBool true refl refl)
