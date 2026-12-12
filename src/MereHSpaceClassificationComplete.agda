{-# OPTIONS --safe --cubical --guardedness #-}
module MereHSpaceClassificationComplete where

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.HITs.PropositionalTruncation as PT using (∣_∣₁)
open import MereHSpaceClassification
  using (MereClassification; mere-equiv-at)
open import HSpaceMereClassification using (HSpaceExists; AllowedDimension)
import MereLowDimensions as W
import HSpaceNecessity as N
open import MereS7Witness using (mere-S7)

classification : MereClassification
classification = record
  { necessity = N.necessity
  ; witness-0 = PT.∣ W.witness-0 ∣₁
  ; witness-1 = PT.∣ W.witness-1 ∣₁
  ; witness-3 = PT.∣ W.witness-3 ∣₁
  ; witness-7 = mere-S7
  }

sphere-HSpace-mere-classification : (n : ℕ)
  → HSpaceExists n ≃ AllowedDimension n
sphere-HSpace-mere-classification = mere-equiv-at classification
