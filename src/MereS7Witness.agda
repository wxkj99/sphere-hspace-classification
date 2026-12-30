{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}
module MereS7Witness where

open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; ∣_∣₁)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Sphere.Lattice.Witnesses public using (witness-7)

mere-S7 : ∥ HSpace (S₊∙ 7) ∥₁
mere-S7 = ∣ witness-7 ∣₁
