{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionSmashFirstStagePathAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (assoc)
import Hopf.StableRecognitionFiberPasting as Pasting

private
  extend-frame : {Z : Type} {x y z w : Z}
    (p : x ≡ y) (q : y ≡ z) (r : x ≡ z) (s : y ≡ w)
    → p ∙ q ≡ r → p ∙ s ≡ r ∙ (sym q ∙ s)
  extend-frame p q r s h = cong (p ∙_) (sym (Pasting.cancel-right-tail q s))
    ∙ assoc p q (sym q ∙ s)
    ∙ cong (_∙ (sym q ∙ s)) h

-- The three hypotheses are the two complete generator-composition
-- faces and the complete null square.  This lemma only performs
-- path algebra; the actual faces are supplied by separate geometry.
normalize : {Z : Type} {b c d e u v h z : Z}
  (r : b ≡ u) (upper : u ≡ h) (right : h ≡ v)
  (before : b ≡ v) (null : b ≡ c) (after : c ≡ e)
  (variation : v ≡ e) (extend : c ≡ d) (unit : d ≡ z)
  (constant : z ≡ e) {w : Z} (tail : z ≡ w) (point : w ≡ w)
  → r ∙ upper ∙ right ≡ before
  → null ∙ after ≡ before ∙ variation
  → extend ∙ unit ∙ constant ≡ after
  → sym r ∙ ((null ∙ (extend ∙ (unit ∙ tail))) ∙ point)
    ≡ upper ∙ (right ∙ (variation ∙ (sym constant ∙ (tail ∙ point))))
normalize r upper right before null after variation extend unit constant tail point
  restrict-face null-face extend-face =
    cong (sym r ∙_) (sym (assoc null (extend ∙ (unit ∙ tail)) point)
      ∙ cong (null ∙_) (sym (assoc extend (unit ∙ tail) point)
        ∙ cong (extend ∙_) (sym (assoc unit tail point))))
    ∙ cong (λ q → sym r ∙ (null ∙ q))
        (assoc extend unit (tail ∙ point)
         ∙ extend-frame (extend ∙ unit) constant after (tail ∙ point)
           (sym (assoc extend unit constant) ∙ extend-face))
    ∙ cong (sym r ∙_)
        (assoc null after (sym constant ∙ (tail ∙ point))
         ∙ cong (_∙ (sym constant ∙ (tail ∙ point))) null-face
         ∙ sym (assoc before variation (sym constant ∙ (tail ∙ point))))
    ∙ assoc (sym r) before (variation ∙ (sym constant ∙ (tail ∙ point)))
    ∙ cong (_∙ (variation ∙ (sym constant ∙ (tail ∙ point))))
        (cong (sym r ∙_) (sym restrict-face)
         ∙ Pasting.cancel-left-tail r (upper ∙ right))
    ∙ sym (assoc upper right (variation ∙ (sym constant ∙ (tail ∙ point))))
