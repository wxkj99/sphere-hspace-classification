{-

Gray, step 4: C_[id_Y , f] ≃ P₁ = Pushout (Unit × X ←p₁─ X ∨ X ─p₂→ Y × X).

Chain of isomorphisms
  C_w  ≅  Pushout w (const tt)                         (symPushout)
       ≅  Pushout (inr ∘ joinTo⋁) (const tt)             (P₀ ≃ Y, homotopy w ~ g ∘ joinTo⋁)
       ≅  Pushout p₁ (inl ∘ eV ∘ fv)                     (pasting)
       ≅  P₁                                            (Y × X ≃ cofib joinTo⋁)

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.GrayCofib where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function
open import Cubical.Foundations.Path using (flipSquare)

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.HITs.Susp renaming (toSusp to σ)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.Join

open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.WhiteheadProducts.Base using (joinTo⋁)
open import Cubical.Homotopy.WhiteheadProducts.Generalised.Join.Base using (·wh)

open import Pi5S3.Proofs.GrayPaste
open import Pi5S3.Proofs.GrayApprox
import Pi5S3.Proofs.GrayProduct as Prod

private
  -- the path algebra needed for w ~ g ∘ joinTo⋁
  lemSq : ∀ {ℓ} {Y : Type ℓ} {y₁ n : Y} (s : y₁ ≡ n) (l : y₁ ≡ y₁) (m : n ≡ n)
    → PathP (λ i → (l ∙∙ sym (sym s ∙ refl) ∙∙ m) i
                  ≡ ((sym s ∙∙ l ∙∙ s) ∙ (refl ∙∙ m ∙∙ refl)) i) s refl
  lemSq {y₁ = y₁} s l =
    J (λ n s → (m : n ≡ n) → PathP (λ i → (l ∙∙ sym (sym s ∙ refl) ∙∙ m) i
                  ≡ ((sym s ∙∙ l ∙∙ s) ∙ (refl ∙∙ m ∙∙ refl)) i) s refl)
      (λ m → flipSquare (main m)) s
    where
    dRefl : (p : y₁ ≡ y₁) → refl ∙∙ p ∙∙ refl ≡ p
    dRefl p = doubleCompPath≡compPath refl p refl ∙ sym (lUnit _) ∙ sym (rUnit p)

    main : (m : y₁ ≡ y₁) → l ∙∙ sym (refl ∙ refl) ∙∙ m
                         ≡ (refl ∙∙ l ∙∙ refl) ∙ (refl ∙∙ m ∙∙ refl)
    main m = cong (λ t → l ∙∙ t ∙∙ m) (cong sym (sym (rUnit refl)))
           ∙ doubleCompPath≡compPath l refl m
           ∙ cong (l ∙_) (sym (lUnit m))
           ∙ cong₂ _∙_ (sym (dRefl l)) (sym (dRefl m))

module Cofib {ℓ : Level} (A B : Pointed ℓ)
             (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) where

  open Approx A B f using (X ; Y ; X∙ ; p₁ ; p₂ ; P₁)

  Y∙ : Pointed ℓ
  Y∙ = Susp∙ (typ B)

  -- [id_Y , f]
  w : join (typ B) (typ A) → Y
  w = fst (·wh B A (idfun∙ Y∙) f)

  jW : join (typ B) (typ A) → Y∙ ⋁ X∙
  jW = joinTo⋁ {A = B} {B = A}

  open Collapse {X∙ = X∙} (fst f)
    using (V ; fv ; Q ; P₀≃Y)
    renaming (P₀ to P₀c)

  ------------------------------------------------------------------
  -- V ≃ Y ∨ X

  eV : V → Y∙ ⋁ X∙
  eV (inl y) = inl y
  eV (inr x) = inr x
  eV (push tt i) = ((λ k → inl (snd f k)) ∙ push tt) i

  eV⁻ : Y∙ ⋁ X∙ → V
  eV⁻ (inl y) = inl y
  eV⁻ (inr x) = inr x
  eV⁻ (push tt i) = ((λ k → inl (snd f (~ k))) ∙ push tt) i

  eV-sec : (v : Y∙ ⋁ X∙) → eV (eV⁻ v) ≡ v
  eV-sec (inl y) = refl
  eV-sec (inr x) = refl
  eV-sec (push tt i) j = lem j i
    where
    lem : cong eV ((λ k → inl (snd f (~ k))) ∙ push tt) ≡ push tt
    lem = cong-∙ eV (λ k → inl (snd f (~ k))) (push tt)
        ∙ assoc _ _ _
        ∙ cong (_∙ push tt) (lCancel (λ k → inl (snd f k)))
        ∙ sym (lUnit _)

  eV-ret : (v : V) → eV⁻ (eV v) ≡ v
  eV-ret (inl y) = refl
  eV-ret (inr x) = refl
  eV-ret (push tt i) j = lem j i
    where
    lem : cong eV⁻ ((λ k → inl (snd f k)) ∙ push tt) ≡ push tt
    lem = cong-∙ eV⁻ (λ k → inl (snd f k)) (push tt)
        ∙ assoc _ _ _
        ∙ cong (_∙ push tt) (rCancel (λ k → inl (snd f k)))
        ∙ sym (lUnit _)

  eV⁻≃ : (Y∙ ⋁ X∙) ≃ V
  eV⁻≃ = isoToEquiv (iso eV⁻ eV eV-ret eV-sec)

  ------------------------------------------------------------------
  -- P₀ := Pushout p₁ (eV ∘ fv) ≃ Y

  P₀ : Type ℓ
  P₀ = Pushout p₁ (eV ∘ fv)

  P₀→P₀c : P₀ → P₀c
  P₀→P₀c = Iso.fun (pushoutIso p₁ (eV ∘ fv) p₁ fv (idEquiv _) (idEquiv _) eV⁻≃
                      refl (funExt (λ m → eV-ret (fv m))))

  isEquivP₀→P₀c : isEquiv P₀→P₀c
  isEquivP₀→P₀c = isoToIsEquiv (pushoutIso p₁ (eV ∘ fv) p₁ fv (idEquiv _) (idEquiv _) eV⁻≃
                      refl (funExt (λ m → eV-ret (fv m))))

  Q' : P₀ → Y
  Q' = Q ∘ P₀→P₀c

  isEquivQ' : isEquiv Q'
  isEquivQ' = compEquiv (_ , isEquivP₀→P₀c) (isoToEquiv P₀≃Y) .snd

  -- g = Q' ∘ inr
  g : Y∙ ⋁ X∙ → Y
  g v = Q' (inr v)

  Hw : (z : join (typ B) (typ A)) → g (jW z) ≡ w z
  Hw (inl b) = snd f
  Hw (inr a) = refl
  Hw (push b a i) =
    subst (λ P → PathP (λ i → P i ≡ w (push b a i)) (snd f) refl)
          (sym (e b a))
          (lemSq (snd f) (cong (fst f) (σ A a)) (σ B b)) i
    where
    e : (b : typ B) (a : typ A)
      → cong (g ∘ jW) (push b a)
      ≡ (cong (fst f) (σ A a) ∙∙ sym (sym (snd f) ∙ refl) ∙∙ σ B b)
    e b a = cong-∙∙ g (λ i → inr (σ A a i)) (sym (push tt)) (λ i → inl (σ B b i))
          ∙ cong (λ t → cong (fst f) (σ A a) ∙∙ sym t ∙∙ σ B b)
                 (cong-∙ (λ v → Q (inr v)) (λ k → inl (snd f (~ k))) (push tt))

  ------------------------------------------------------------------
  -- the chain

  RHS : Type ℓ
  RHS = Pushout (λ z → (inr (jW z) :> P₀)) (λ (_ : join (typ B) (typ A)) → tt)

  I1 : Iso (cofib w) (Pushout w (λ _ → tt))
  I1 = equivToIso (symPushout _ _)

  I2 : Iso (Pushout w (λ _ → tt)) RHS
  I2 = pushoutIso w (λ _ → tt) (λ z → inr (jW z)) (λ _ → tt)
         (idEquiv _) (invEquiv (Q' , isEquivQ')) (idEquiv _)
         (funExt λ z → cong (invEq (Q' , isEquivQ')) (sym (Hw z))
                      ∙ retEq (Q' , isEquivQ') (inr (jW z)))
         refl

  cofibW : Type ℓ
  cofibW = Pushout jW (λ _ → tt)

  LHS : Type ℓ
  LHS = Pushout p₁ (λ m → (inl (eV (fv m)) :> cofibW))

  I3 : Iso RHS LHS
  I3 = invIso (pasteIso p₁ (eV ∘ fv) jW)

  Ψ : Iso (Y × X) cofibW
  Ψ = Prod.Iso-Susp×Susp-cofibJoinTo⋁ (typ B) (typ A) (pt B) (pt A)

  H₂ : (m : X∙ ⋁ X∙) → ⋁↪ (eV (fv m)) ≡ p₂ m
  H₂ (inl x) = refl
  H₂ (inr x) = ΣPathP (sym (snd f) , refl)
  H₂ (push tt i) =
    subst (λ P → PathP (λ i → P i ≡ p₂ (push tt i)) refl (ΣPathP (sym (snd f) , refl)))
          (sym e)
          (lemH (snd f)) i
    where
    e : cong (λ m → ⋁↪ (eV (fv m))) (push tt)
      ≡ (λ k → (snd f k , (north :> X))) ∙ refl
    e = cong-∙ ⋁↪ (λ k → inl (snd f k)) (push tt)

    lemH : {y₁ : Y} (s : y₁ ≡ north)
      → PathP (λ i → ((λ k → (s k , (north :> X))) ∙ refl) i ≡ (y₁ , north))
              refl (ΣPathP (sym s , refl))
    lemH {y₁} s = J (λ n s → PathP (λ i → ((λ k → (s k , (north :> X))) ∙ refl) i ≡ (y₁ , north))
                                  refl (ΣPathP (sym s , refl)))
                    (flipSquare (sym (rUnit refl))) s

  I4 : Iso LHS P₁
  I4 = pushoutIso p₁ (λ m → inl (eV (fv m))) p₁ p₂
         (idEquiv _) (idEquiv _) (isoToEquiv (invIso Ψ))
         refl
         (funExt λ m → funExt⁻ (Prod.Susp×Susp→cofibW≡ (typ B) (typ A) (pt B) (pt A))
                                (eV (fv m))
                     ∙ H₂ m)

  C≅P₁ : Iso (cofib w) P₁
  C≅P₁ = compIso I1 (compIso I2 (compIso I3 I4))
