{-# OPTIONS --cubical --safe --guardedness --lossy-unification #-}
module HSpaceNecessity where

open import Basics
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
import Cubical.HITs.PropositionalTruncation as PT
open import HSpaceMereClassification
  using (HSpaceExists; AllowedDimension; allowed-dimension-is-prop)
import HSpace.ThomSquare as Thom
open import Hopf.Dimensions
open import Hopf.Adem using (module Linear; head-term; power-head; componentH; entry-zero)
import Hopf.Triple.Assemble as Assemble
import Hopf.Pair.Obstruction as Pair
open import LW.CohBase using (SqH-top)
open import HSpace.SquareGap

private
  primary : ∀ d → Plane d → ∀ l a → suc a < pow2 l → suc a + pow2 l ≡ d → Empty.⊥
  primary d P l a small grade = square (sym (SqH-top d t) ∙ nil)
    where
    open Plane P using (C; t; gap; square)

    -- Only the initial term of Sq^(1+a) Sq^(2^l) can survive.
    r = suc a
    b = pow2 l
    N = d +' d
    vanish : ∀ i → 0 < i → i < d → componentH (i + d) N (componentH d (i + d) t) ≡ zeroH N
    vanish i p q = cong (componentH (i + d) N) (gap-left gap i p q _) ∙ entry-zero (i + d) N

    nil : componentH d N t ≡ zeroH N
    nil = cong (λ c → Linear.scale {C} N c (componentH d N t)) (sym (power-head l r small))
      ∙ sym (head-term d N t r b (cong (d +_) grade ∙ sym (+'≡+ d d))
          (λ i p q _ → vanish i p
            (subst (i <_) grade (≤<-trans (≤-trans ≤SumLeft q) (<-trans small (<-+ʳ zero-<suc))))))
      ∙ cong (componentH (d + b) N) (gap b (pow2-positive l) (subst (b <_) grade (<-+ʳ zero-<suc)) _)
      ∙ entry-zero (d + b) N

  secondary : ∀ k → Plane (pow2 (4 + k)) → Empty.⊥
  secondary k P = Assemble.At.obstruction k Y v suspended-gap
    (Pair.At.transfer (pow2 (4 + k)) (≤-+-≤ (pow2-positive (3 + k)) (pow2-positive (3 + k))) P)
    where open Plane P

  -- Write d = 2ˡ + r. Only r = 0 and l ≥ 4 require the secondary obstruction.
  classify : ∀ k l r → r < pow2 l → r + pow2 l ≡ 2 + k → Plane (2 + k) → AllowedDimension (suc k)
  classify k l (suc r) small e P = Empty.rec (primary (2 + k) P l r small e)
  classify k 0 0 _ e P = Empty.rec (znots (injSuc e))
  classify k 1 0 _ e P = inr (inl (injSuc (sym e)))
  classify k 2 0 _ e P = inr (inr (inl (injSuc (sym e))))
  classify k 3 0 _ e P = inr (inr (inr (injSuc (sym e))))
  classify k (suc (suc (suc (suc l)))) 0 _ e P =
    Empty.rec (subst (λ d → Plane d → Empty.⊥) e (secondary l) P)

actual-necessity : (n : ℕ) → HSpace (S₊∙ n) → AllowedDimension n
actual-necessity zero h = inl refl
actual-necessity (suc k) h =
  let l , r , small , e = bracket (suc k)
  in classify k l r small e
    (_ , T.j , T.representative , T.bottom-connected , T.off , T.bottom-nonzero , T.square-nonzero)
  where module T = Thom.At k h

necessity : (n : ℕ) → HSpaceExists n → AllowedDimension n
necessity n = PT.rec (allowed-dimension-is-prop n) (actual-necessity n)
