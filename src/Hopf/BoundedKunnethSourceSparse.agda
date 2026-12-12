{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethSourceSparse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (pathToIso)
open import Cubical.Data.Bool using (Bool; false; isSetBool)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (Dec; Discrete; yes; no; ¬_)
import Cubical.Data.Empty as Empty

module At (S I : Type) (level : I → S) (s₀ : S) (disc : Discrete S)
  (T : S → Type) (z : (s : S) → T s)
  (diagonal : Bool ≃ T s₀)
  (off : (s : S) → ¬ (s ≡ s₀) → isContr (T s)) where

  Source = (i : I) → T (level i)
  Sparse = Σ[ v ∈ (I → Bool) ] ((i : I) → ¬ (level i ≡ s₀) → v i ≡ false)

  Bit : S → Type
  Bit s = Σ[ b ∈ Bool ] (¬ (s ≡ s₀) → b ≡ false)

  diagonal-iso : (s : S) → s ≡ s₀ → Iso (T s) Bool
  diagonal-iso s p = compIso (pathToIso (cong T p)) (invIso (equivToIso diagonal))

  component : (s : S) → Dec (s ≡ s₀) → Iso (T s) (Bit s)
  component s (yes p) .Iso.fun x = Iso.fun (diagonal-iso s p) x , λ bad → Empty.rec (bad p)
  component s (yes p) .Iso.inv v = Iso.inv (diagonal-iso s p) (v .fst)
  component s (yes p) .Iso.sec v = Σ≡Prop (λ _ → isPropΠ λ _ → isSetBool _ _)
    (Iso.sec (diagonal-iso s p) (v .fst))
  component s (yes p) .Iso.ret x = Iso.ret (diagonal-iso s p) x
  component s (no bad) .Iso.fun x = false , λ _ → refl
  component s (no bad) .Iso.inv v = z s
  component s (no bad) .Iso.sec v = Σ≡Prop (λ _ → isPropΠ λ _ → isSetBool _ _) (sym (v .snd bad))
  component s (no bad) .Iso.ret x = isContr→isProp (off s bad) (z s) x

  coordinates : Iso Source Sparse
  coordinates .Iso.fun x = (λ i → Iso.fun (component (level i) (disc (level i) s₀)) (x i) .fst) ,
    λ i → Iso.fun (component (level i) (disc (level i) s₀)) (x i) .snd
  coordinates .Iso.inv v i = Iso.inv (component (level i) (disc (level i) s₀)) (v .fst i , v .snd i)
  coordinates .Iso.sec v = Σ≡Prop (λ _ → isPropΠ2 λ _ _ → isSetBool _ _)
    (funExt λ i → cong fst (Iso.sec (component (level i) (disc (level i) s₀)) (v .fst i , v .snd i)))
  coordinates .Iso.ret x = funExt λ i → Iso.ret (component (level i) (disc (level i) s₀)) (x i)
