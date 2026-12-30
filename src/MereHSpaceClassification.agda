{-# OPTIONS --safe --cubical --guardedness #-}
module MereHSpaceClassification where

open import HSpaceMereClassification using (HSpaceExists; module With)

open With HSpaceExists (λ _ u → u) public
  renaming (Classification to MereClassification; module Classification to MereClassification;
            equiv-at to mere-equiv-at)
