{-# OPTIONS --safe #-}
module Hopf.LocalSquares where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; _+_; +-comm)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import LW.StableOperation using (Sq∙)

-- In the unstable range Sqʳ on Hᵐ is zero. In range, retain the
-- actual map AND its basepoint path from the local LW development.
opaque
  pointedSquare : (r m : ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 (m + r)
  pointedSquare r m with ≤Dec r m
  ... | no _ = (λ _ → 0ₖ {G = ℤ/2} (m + r)) , refl
  ... | yes bound = subst (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n)
                          (+'≡+ r m ∙ +-comm r m) (Sq∙ m r bound)

  pointedSquare-in-range : ∀ r m (p : r ≤ m) → pointedSquare r m ≡
    subst (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n) (+'≡+ r m ∙ +-comm r m) (Sq∙ m r p)
  pointedSquare-in-range r m p with ≤Dec r m
  ... | no np = Empty.rec (np p)
  ... | yes q = cong (λ w → subst (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n)
                                  (+'≡+ r m ∙ +-comm r m) (Sq∙ m r w)) (isProp≤ q p)
