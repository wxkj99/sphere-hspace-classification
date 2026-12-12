{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedNativeRange where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionDerivedIndices

-- The actual finite offset leaves room already in the NATIVE stage,
-- not only after adding the triangular shift.  Thus page-product
-- induction may stay in the stable subfamily a,b >= 3, preserved by
-- every native window shift, without asserting geometry at stage 0.
native-below-source : (s a : ℕ) → a ≤ source-stage s a
native-below-source s a = subst (a ≤_) (sym (source-stage-formula s a)) ≤SumLeft

shift-preserves : (h a : ℕ) → 3 ≤ a → 3 ≤ h + a
shift-preserves h a large = ≤-trans large ≤SumRight

source-large : (s a : ℕ) → 3 ≤ a → 3 ≤ source-stage s a
source-large s a large = ≤-trans large (native-below-source s a)

private
  room : (D : ℕ) → 3 + (guard D · guard D + guard D) ≤ offset D
  room D = D · D + 11 · D + 23 , solveℕ!

  upper : (D s q : ℕ) → s ≤ guard D → q ≤ guard D
    → triangle s + q ≤ guard D · guard D + guard D
  upper D s q pages height = ≤-+-≤
    (≤-trans (triangle-square s)
      (≤-trans (≤-·ʳ {k = s} pages) (≤-·ˡ {k = guard D} pages))) height

finite-native : (D s p q : ℕ) (coordinates : Coordinates (offset D) s p q)
  → s ≤ guard D → p + q ≤ guard D → 3 ≤ Coordinates.a coordinates
finite-native D s p q coordinates pages total = ≤-+-cancelʳ {k = triangle s + q}
  (subst (3 + (triangle s + q) ≤_) (sym total-stage)
    (≤-trans (≤-+ˡ {k = 3} (upper D s q pages (≤-+-transˡ total))) (room D)))
  where
  total-stage : Coordinates.a coordinates + (triangle s + q) ≡ offset D
  total-stage = +-assoc (Coordinates.a coordinates) (triangle s) q ∙ Coordinates.stage coordinates

selected-native : (D s p q : ℕ) (pages : s ≤ guard D) (total : p + q ≤ guard D)
  → 3 ≤ Coordinates.a (finite-coordinates D s p q pages total)
selected-native D s p q pages total = finite-native D s p q
  (finite-coordinates D s p q pages total) pages total
