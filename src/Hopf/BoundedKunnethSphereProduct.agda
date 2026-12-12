{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethSphereProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π')

private
  cons : ∀ {n} (P : Fin (suc n) → Type) → P fz
    → ((i : Fin n) → P (fs i)) → (i : Fin (suc n)) → P i
  cons P x xs fz = x
  cons P x xs (fs i) = xs i

  cons-eta : ∀ {n} (P : Fin (suc n) → Type) (x : (i : Fin (suc n)) → P i)
    → cons P (x fz) (λ i → x (fs i)) ≡ x
  cons-eta P x = funExt λ { fz → refl ; (fs i) → refl }

  truncated-cons : ∀ n (P : Fin (suc n) → Type)
    → ST.∥ P fz ∥₂ → ST.∥ ((i : Fin n) → P (fs i)) ∥₂
    → ST.∥ ((i : Fin (suc n)) → P i) ∥₂
  truncated-cons n P = ST.rec2 ST.squash₂ λ x xs → ST.∣ cons P x xs ∣₂

  head-cons : ∀ n P x xs → ST.map (λ f → f fz) (truncated-cons n P x xs) ≡ x
  head-cons n P = ST.elim2 (λ _ _ → ST.isSetPathImplicit) λ _ _ → refl

  tail-cons : ∀ n P x xs (i : Fin n)
    → ST.map (λ f → f (fs i)) (truncated-cons n P x xs) ≡ ST.map (λ f → f i) xs
  tail-cons n P = ST.elim2 (λ _ _ → isSetΠ λ _ → ST.isSetPathImplicit) λ _ _ _ → refl

finite-trunc : (count : ℕ) (P : Fin count → Type)
  → Iso ST.∥ ((i : Fin count) → P i) ∥₂ ((i : Fin count) → ST.∥ P i ∥₂)
finite-trunc count P .Iso.fun x i = ST.map (λ f → f i) x
finite-trunc zero P .Iso.inv x = ST.∣ (λ ()) ∣₂
finite-trunc (suc n) P .Iso.inv x = truncated-cons n P (x fz)
  (Iso.inv (finite-trunc n (λ i → P (fs i))) (λ i → x (fs i)))
finite-trunc zero P .Iso.sec x = funExt λ ()
finite-trunc (suc n) P .Iso.sec x = funExt λ
  { fz → head-cons n P (x fz) _
  ; (fs i) → tail-cons n P (x fz) _ i
    ∙ cong (λ f → f i) (Iso.sec (finite-trunc n (λ i → P (fs i))) (λ i → x (fs i))) }
finite-trunc zero P .Iso.ret = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong ST.∣_∣₂ (funExt λ ()))
finite-trunc (suc n) P .Iso.ret = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ f → cong (truncated-cons n P ST.∣ f fz ∣₂)
    (Iso.ret (finite-trunc n (λ i → P (fs i))) ST.∣ (λ i → f (fs i)) ∣₂)
    ∙ cong ST.∣_∣₂ (cons-eta P f))

product : (count : ℕ) (P : Fin count → Pointed₀) → Pointed₀
product count P = ((i : Fin count) → typ (P i)) , λ i → pt (P i)

pointed-product : (A : Pointed₀) (count : ℕ) (P : Fin count → Pointed₀)
  → Iso (A →∙ product count P) ((i : Fin count) → A →∙ P i)
pointed-product A count P .Iso.fun f i = (λ x → f .fst x i) , λ j → f .snd j i
pointed-product A count P .Iso.inv f = (λ x i → f i .fst x) , λ j i → f i .snd j
pointed-product A count P .Iso.sec f = refl
pointed-product A count P .Iso.ret f = refl

sphere-product : (k count : ℕ) (P : Fin count → Pointed₀)
  → Iso (π' k (product count P)) ((i : Fin count) → π' k (P i))
sphere-product k count P = compIso (ST.setTruncIso (pointed-product (S₊∙ k) count P))
  (finite-trunc count (λ i → S₊∙ k →∙ P i))
