{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Annihilator.HomotopyConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed; _→∙_)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation using (setTrunc≃Trunc2)
open import Cubical.Homotopy.Loopspace using (Ω^→)
open import Cubical.Homotopy.Connected
  using (isConnectedFun; isConnectedΩ^→; connectedTruncEquiv)
open import Cubical.Homotopy.Group.Base
  using (π; πGr; π'Gr; πHom; GroupHomπ≅π'PathP;
         π'∘∙Hom'; π'∘∙Hom'≡π'∘∙fun; π'∘∙Hom)

-- §1 of analysis/14-low-stem-comparisons.md only.
-- πGr n is the group π_{n+1}; looping n+1 times leaves index 2.
connectedFun→πEquiv : {A B : Pointed ℓ-zero} (n : ℕ) (f : A →∙ B)
  → isConnectedFun (3 + n) (fst f)
  → GroupEquiv (πGr n A) (πGr n B)
connectedFun→πEquiv {A = A} {B = B} n f conf =
  (fst (πHom n f) , subst isEquiv canonicalMap (snd πA≃πB))
  , snd (πHom n f)
  where
  remainingIndex : (k : ℕ) → suc (suc k) ∸ k ≡ 2
  remainingIndex zero = refl
  remainingIndex (suc k) = remainingIndex k

  connΩ^→f : isConnectedFun 2 (fst (Ω^→ (suc n) f))
  connΩ^→f =
    subst (λ k → isConnectedFun k (fst (Ω^→ (suc n) f)))
      (remainingIndex n)
      (isConnectedΩ^→ (suc (suc n)) (suc n) f conf)

  πA≃πB : π (suc n) A ≃ π (suc n) B
  πA≃πB = compEquiv setTrunc≃Trunc2
    (compEquiv (connectedTruncEquiv 2 (fst (Ω^→ (suc n) f)) connΩ^→f)
      (invEquiv setTrunc≃Trunc2))

  canonicalMap : fst πA≃πB ≡ fst (πHom n f)
  canonicalMap =
    funExt (ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl))

-- Transport invertibility through the loop/sphere comparison, then to
-- canonical postcomposition. The map and homomorphism law stay stock.
connectedFun→π'Equiv : {A B : Pointed ℓ-zero} (n : ℕ) (f : A →∙ B)
  → isConnectedFun (3 + n) (fst f)
  → GroupEquiv (π'Gr n A) (π'Gr n B)
connectedFun→π'Equiv {A = A} {B = B} n f conf =
  (fst (π'∘∙Hom n f)
    , subst isEquiv (π'∘∙Hom'≡π'∘∙fun n f) transportedIsEquiv)
  , snd (π'∘∙Hom n f)
  where
  transportedIsEquiv : isEquiv (fst (π'∘∙Hom' n f))
  transportedIsEquiv =
    transport
      (λ i → isEquiv
        (fst (transport-filler
          (λ j → GroupHomπ≅π'PathP A B n n j) (πHom n f) i)))
      (snd (fst (connectedFun→πEquiv n f conf)))
