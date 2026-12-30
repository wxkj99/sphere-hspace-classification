{-# OPTIONS --safe --cubical --no-import-sorts --guardedness #-}
module Sphere.SuspCup where

open import Topology
open import Cubical.Foundations.GroupoidLaws using (rCancel)
open import Cubical.Algebra.Ring using (Ring; Ring→AbGroup)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct

-- Slide the first factor towards the south pole. The nullhomotopy at
-- the north pole makes that edge independent of the chosen meridian.
SuspCupSquare-left : ∀ {ℓF ℓR} {F : Type ℓF} (R : Ring ℓR) (n : ℕ)
  (c : Susp F → EM (Ring→AbGroup R) n) → c north ≡ 0ₖ n
  → (x : Susp F)
  → _⌣ₖ_ {G'' = R} {n = n} {m = n} (c x) (c x)
    ≡ _⌣ₖ_ {G'' = R} {n = n} {m = n} (c south) (c x)
SuspCupSquare-left R n c p = slide
  where
  cup = _⌣ₖ_ {G'' = R} {n = n} {m = n}
  q : ∀ x → cup x (c north) ≡ 0ₖ {G = Ring→AbGroup R} (n +' n)
  q x = cong (cup x) p ∙ ⌣ₖ-0ₖ {G'' = R} n n x
  slide : ∀ x → cup (c x) (c x) ≡ cup (c south) (c x)
  slide north = q (c north) ∙ sym (q (c south))
  slide south = refl
  slide (merid a i) =
    J (λ b e → PathP (λ j → cup (e j) (e j) ≡ cup b (e j)) (q (c north) ∙ sym (q b)) refl)
      (rCancel (q (c north))) (cong c (merid a)) i
