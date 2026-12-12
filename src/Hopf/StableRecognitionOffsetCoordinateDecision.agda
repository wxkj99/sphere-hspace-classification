{-# OPTIONS --safe #-}
module Hopf.StableRecognitionOffsetCoordinateDecision where

-- Exact physical coordinates are a proposition and are decidable.
-- A global grid map may therefore be extended by zero only where no
-- actual coordinate exists, without depending on a witness choice.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary
open import Hopf.StableRecognitionDerivedIndices using (Coordinates; triangle)
import Hopf.StableRecognitionDerivedCoordinates as Existing

is-prop : ∀ {M s p q} → isProp (Coordinates M s p q)
is-prop {M} {s} {p} {q} c d i .Coordinates.a = Existing.a-unique c d i
is-prop {M} {s} {p} {q} c d i .Coordinates.k = Existing.k-unique c d i
is-prop {M} {s} {p} {q} c d i .Coordinates.stage = isProp→PathP
  (λ j → isSetℕ ((Existing.a-unique c d j + triangle s) + q) M)
  (Coordinates.stage c) (Coordinates.stage d) i
is-prop {M} {s} {p} {q} c d i .Coordinates.degree = isProp→PathP
  (λ j → isSetℕ ((Existing.k-unique c d j + s) + (p + q + 3)) M)
  (Coordinates.degree c) (Coordinates.degree d) i

from-bounds : ∀ {M s p q} → triangle s + q ≤ M → s + (p + q + 3) ≤ M
  → Coordinates M s p q
from-bounds a k .Coordinates.a = fst a
from-bounds a k .Coordinates.k = fst k
from-bounds {s = s} {q = q} a k .Coordinates.stage = sym (+-assoc (fst a) (triangle s) q) ∙ snd a
from-bounds {s = s} {p} {q} a k .Coordinates.degree = sym (+-assoc (fst k) s (p + q + 3)) ∙ snd k

stage-bound : ∀ {M s p q} → Coordinates M s p q → triangle s + q ≤ M
stage-bound {s = s} {q = q} c = Coordinates.a c ,
  (+-assoc (Coordinates.a c) (triangle s) q ∙ Coordinates.stage c)

degree-bound : ∀ {M s p q} → Coordinates M s p q → s + (p + q + 3) ≤ M
degree-bound {s = s} {p} {q} c = Coordinates.k c ,
  (+-assoc (Coordinates.k c) s (p + q + 3) ∙ Coordinates.degree c)

decide : (M s p q : ℕ) → Dec (Coordinates M s p q)
decide M s p q with ≤Dec (triangle s + q) M | ≤Dec (s + (p + q + 3)) M
... | yes a | yes k = yes (from-bounds a k)
... | no bad | _ = no (λ c → bad (stage-bound c))
... | yes _ | no bad = no (λ c → bad (degree-bound c))
