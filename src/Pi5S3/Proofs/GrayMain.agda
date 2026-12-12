{-

Theorem 1 (Gray): for A (a-1)-connected, B pointed and f : ΣA →∙ ΣB there
is a 2a-connected pointed map γ : C_[id_ΣB , f] →∙ fib(pinch_f).

γ is the composite

  C_[id,f] ≅ P₁ ─(2a)→ R₂ ─(2a)→ R ≃ fib(pinch_f)

(GrayCofib, GrayApprox, GrayDescent).

-}
{-# OPTIONS --lossy-unification #-}
module Pi5S3.Proofs.GrayMain where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Function

open import Cubical.Data.Nat.Base using (ℕ ; zero ; suc ; _+_ ; _·_)
open import Cubical.Data.Nat.Properties using (+-suc ; +-zero ; +-comm)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.HITs.Susp renaming (toSusp to σ)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
open import Cubical.HITs.Join

open import Cubical.Homotopy.Connected

open import Pi5S3.Base
open import Pi5S3.Gray using (GrayStatement)
open import Pi5S3.Proofs.GrayDescent
open import Pi5S3.Proofs.GrayApprox
open import Pi5S3.Proofs.GrayCofib
import Pi5S3.Proofs.GrayProduct as Prod

private
  2a+2 : (a : ℕ) → suc a + suc a ≡ 2 · a + 2
  2a+2 a = cong suc (+-suc a a)
         ∙ cong (λ n → suc (suc (a + n))) (sym (+-zero a))
         ∙ +-comm 2 (a + (a + 0))

  -- transport in a family of paths with varying start point
  transpPathL : ∀ {ℓ} {A : Type ℓ} {a b c : A} (α : a ≡ b) (p : a ≡ c)
    → transport (λ i → α i ≡ c) p ≡ sym α ∙ p
  transpPathL {a = a} {c = c} =
    J (λ b α → (p : a ≡ c) → transport (λ i → α i ≡ c) p ≡ sym α ∙ p)
      λ p → transportRefl p ∙ lUnit p

module _ {ℓ : Level} (a : ℕ) (A B : Pointed ℓ)
         (conA : isConnected (suc a) (typ A))
         (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) where

  open Approx A B f
  open Conn a conA
  open Cofib A B f using (w ; C≅P₁ ; Ψ)

  γ₀ : cofib w → fiber (pinch (fst f)) north
  γ₀ = invEq fibPinch≃R ∘ R₂→R ∘ P₁→R₂ ∘ Iso.fun C≅P₁

  conγ₀ : isConnectedFun c γ₀
  conγ₀ =
    isConnectedComp (invEq fibPinch≃R) (R₂→R ∘ P₁→R₂ ∘ Iso.fun C≅P₁) c
      (isEquiv→isConnected _ (invEquiv fibPinch≃R .snd) c)
      (isConnectedComp R₂→R (P₁→R₂ ∘ Iso.fun C≅P₁) c conR₂→R
        (isConnectedComp P₁→R₂ (Iso.fun C≅P₁) c conP₁→R₂
          (isEquiv→isConnected _ (isoToIsEquiv C≅P₁) c)))

  ------------------------------------------------------------------
  -- basepoint

  -- γ₀ (inl tt) = (inr (fst q) , transport refl (τ (snd q))) with q = Ψ⁻¹ (inr tt)
  q₀ : Y × X
  q₀ = Iso.inv Ψ (inr tt)

  q₀≡ : q₀ ≡ (north , north)
  q₀≡ = cong (Iso.inv Ψ) (sym (push (inr (pt A))))
      ∙ funExt⁻ (Prod.Susp×Susp→cofibW≡ (typ B) (typ A) (pt B) (pt A)) (inl north)

  step₁ : γ₀ (inl tt) ≡ (inr north , τ north)
  step₁ = cong (λ q → invEq fibPinch≃R (inr (h₂ q))) q₀≡
        ∙ cong (invEq fibPinch≃R) (sym p)
        ∙ retEq fibPinch≃R _
    where
    p : fst fibPinch≃R (inr north , τ north) ≡ inr (north , τ north)
    p = cong (λ t → (inr (north , t) :> R)) (transportRefl (τ north))

  π₀ : Path (cofib (fst f)) (inl tt) (inr north)
  π₀ = push north ∙ (λ i → inr (snd f i))

  step₂ : Path (fiber (pinch (fst f)) north) (inl tt , refl) (inr north , τ north)
  step₂ = ΣPathP (π₀ , toPathP lem)
    where
    lem : transport (λ i → pinch (fst f) (π₀ i) ≡ north) refl ≡ τ north
    lem = transpPathL (cong (pinch (fst f)) π₀) refl
        ∙ sym (rUnit _)
        ∙ cong sym (cong-∙ (pinch (fst f)) (push north) (λ i → inr (snd f i))
                    ∙ sym (rUnit (merid north)))
        ∙ rUnit _
        ∙ cong (sym (merid north) ∙_) (sym (rCancel (merid north)))

  γ : C∙ w →∙ fibPinch∙ (fst f)
  γ = γ₀ , step₁ ∙ sym step₂

Gray-proof : {ℓ : Level} (a : ℕ) (A B : Pointed ℓ)
  (conA : isConnected (suc a) (typ A))
  (f : Susp∙ (typ A) →∙ Susp∙ (typ B))
  → GrayStatement a A B conA f
Gray-proof a A B conA f =
  γ a A B conA f ,
  subst (λ n → isConnectedFun n (γ₀ a A B conA f)) (2a+2 a) (conγ₀ a A B conA f)
