{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightRestrictionLinear where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Cubical.Homotopy.Loopspace using (Ω)
open import Hopf.AdemPresentation using (Op)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus; act-pull)
open import Hopf.LoopingAction using (Gr; tag; down; τ; τ-zero; τ-plus)
open import Hopf.LoopClassEvaluation using (τ-act)
import Hopf.PrimaryFiber as S
import Hopf.CriticalHeightCoefficientTotal as Total

module Transgression (W : Pointed₀) where
  module H = Total.On (typ W)
  module L = Total.On (typ (Ω W))

  private
    at : ∀ n → S.H n (typ W) → L.Total
    at zero x = L.embed (zeroH 0)
    at (suc n) x = L.embed (τ W n x)
    at-zero : ∀ n → at n (zeroH n) ≡ L.z
    at-zero zero = L.embed-zero 0
    at-zero (suc n) = cong L.embed (τ-zero W n) ∙ L.embed-zero n
    at-add : ∀ n (x y : S.H n (typ W)) → at n x L.⊞ at n y ≡ at n (plusH n x y)
    at-add zero x y = cong₂ L._⊞_ (L.embed-zero 0) (L.embed-zero 0)
      ∙ L.unit L.z ∙ sym (L.embed-zero 0)
    at-add (suc n) x y = sym (L.embed-add n (τ W n x) (τ W n y))
      ∙ cong L.embed (sym (τ-plus W n x y))

  lower : H.Total → L.Total
  lower = DS.DS-Rec-Set.f ℕ (λ n → S.H n (typ W)) H.str L.Total DS.trunc
    L.z at L._⊞_ DS.addAssoc DS.addRid DS.addComm at-zero at-add

  graded : Gr (typ (Ω W)) → L.Total
  graded (n , x) = L.embed x

  lower-base : ∀ n (x : S.H n (typ W)) → lower (H.embed x) ≡ graded (down W (tag n x))
  lower-base zero x = refl
  lower-base (suc n) x = refl

  opaque
    lower-action : ∀ n → 0 < n → ∀ r (a : Op r) (x : S.H n (typ W))
      → lower (H.apply a (H.embed x)) ≡ L.apply a (lower (H.embed x))
    lower-action zero positive r a x = Empty.rec (¬-<-zero positive)
    lower-action (suc n) positive r a x = cong L.embed (τ-act W n r a x)

module Pull {X Y : Type} (f : Y → X) where
  module H = Total.On X
  module L = Total.On Y

  map : H.Total → L.Total
  map = DS.DS-Rec-Set.f ℕ (λ n → S.H n X) H.str L.Total DS.trunc L.z
    (λ n x → L.embed (S.pull n f x)) L._⊞_ DS.addAssoc DS.addRid DS.addComm
    L.embed-zero
    (λ n x y → sym (L.embed-add n (S.pull n f x) (S.pull n f y))
      ∙ cong L.embed (pull-plus n f x y))

  opaque
    map-action : ∀ n r (a : Op r) (x : S.H n X)
      → map (H.apply a (H.embed x)) ≡ L.apply a (map (H.embed x))
    map-action n r a x = cong L.embed (sym (act-pull n r a f x))
