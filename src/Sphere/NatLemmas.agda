{-# OPTIONS --safe #-}

module Sphere.NatLemmas where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat

open PlusBis

+'-suc' : (n m : ℕ) → suc (n +' m) ≡ (n +' suc m)
+'-suc' n m = cong suc (+'-comm n m)
           ∙ +'-suc m n
           ∙ +'-comm (suc m) n
