{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Adem.Swap where

open import Basics
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
open import LW.StableAlgebra
open import LW.Division using (RP) renaming (u to uH)
open import LW.TaggedLaws using (swapRP)
open import Hopf.Adem.Extension

module Pair (X : Type) (D : ℕ) (f : Bits) where
  open Tests X D
  open Test
  module B = Base f
  module Inner = Extend B.base V (λ _ → refl) (λ _ → refl)
  module Outer = Extend Inner.ext U (λ _ → refl) (λ _ → refl)
  W = RP × X
  Z = RP × W
  u v : H 1 Z
  u = uH
  v = pullH 1 snd uH
  left : Test Z
  left = Outer.ext
  left-u = Outer.shift
  left-v = Outer.shift-inner uH V (λ _ → refl) Inner.shift

  π : Z → X
  π z = z .snd .snd

  left-base : ∀ n i a → run left n i (pullH n π a) ≡ B.at n i a
  left-base n i a = cong (run left n i) (sym (pull-compose n snd snd a))
    ∙ Outer.constant n i _ ∙ Inner.constant n i a

  swap : Index → Index
  swap (p , e) = e , p

  right : Test Z
  run right n i a = run left n (swap i) (pullH n swapRP a)
  linear right n i a b = cong (run left n (swap i)) (pull-add n swapRP a b) ∙ linear left _ _ _ _
  balance right n i a = E.commₕ D _ _ ∙ balance left n (swap i) (pullH n swapRP a)

  right-u : ∀ n i a → run right (suc n) i (raise n u a) ≡ run right n (U i) a
  right-u n i a = cong (run left _ (swap i)) (pull-raise n swapRP u a) ∙ left-v n (swap i) _
  right-v : ∀ n i a → run right (suc n) i (raise n v a) ≡ run right n (V i) a
  right-v n i a = cong (run left _ (swap i)) (pull-raise n swapRP v a) ∙ left-u n (swap i) _
  right-base : ∀ n i a → run right n i (pullH n π a) ≡ B.at n (swap i) a
  right-base n i a = cong (run left _ (swap i)) (pull-compose n π swapRP a)
    ∙ left-base n (swap i) a
