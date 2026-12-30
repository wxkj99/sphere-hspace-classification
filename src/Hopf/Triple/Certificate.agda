{-# OPTIONS --safe #-}
module Hopf.Triple.Certificate where

open import Basics
open import Cubical.Data.Bool using (_≟_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Hopf.Adem.Binary
open import Hopf.ModTwo using (All; decAll)
open import Hopf.Triple.Degrees

private
  pick : Cell → Window → Bool
  pick (plain _ , plain _) = Window.base
  pick (up _ , plain _) = Window.left
  pick (plain _ , up _) = Window.right
  pick (up _ , up _) = Window.both

  read : Frame → Cell → Bool
  read w (x , y) = pick (x , y) (w (part x) (part y))

parity : (Cell → Bool) → List Cell → Bool
parity f [] = false
parity f (p ∷ ps) = f p ⊕ parity f ps

RowShape : End → Label → List Cell → Type
RowShape side x = All (Shape side x)

private
  vanishes : List Cell → Frame → Type
  vanishes ps w = parity (read w) ps ≡ false

  -- Write E = shift false and O = shift true. Since E² = E, O ∘ E = O
  -- and O² = 0, only E, O and E ∘ O need testing.
  Checks : List Cell → Frame → Type
  Checks ps w = vanishes ps (shift false w) × vanishes ps (shift true w)
    × vanishes ps (shift false (shift true w))

  silent : ∀ ps w → vanishes ps (shift true (shift true w))
  silent [] w = refl
  silent ((plain _ , plain _) ∷ ps) w = silent ps w
  silent ((up _ , plain _) ∷ ps) w = silent ps w
  silent ((plain _ , up _) ∷ ps) w = silent ps w
  silent ((up _ , up _) ∷ ps) w = silent ps w

Zero : List Cell → ℕ → Type
Zero ps u = Checks ps (frame 0 u)

Valid : End → ℕ → Row → Type
Valid side u (x , ps) = Inside x × RowShape side x ps × Zero ps u

line? : ∀ side u r → Dec (Valid side u r)
line? side u (x , ps) = Dec× (inside? x) (Dec× (decAll (fits? side x) ps)
  (Dec× (check (shift false w)) (Dec× (check (shift true w)) (check (shift false (shift true w))))))
  where
  w = frame 0 u
  check : ∀ v → Dec (vanishes ps v)
  check v = parity (read v) ps ≟ false

Line : End → Row → Type
Line side r = ∀ u → Valid side u r

column : ℕ → ℕ → Cell → Bool
column k t (y , z) = norm (deg k y) (deg k z) t

private
  module Scan (ps : List Cell) (h : ∀ u → Zero ps u) where
    -- A zero preserves the tests. A one moves the third test into
    -- the first position and clears the other two.
    carry : ∀ i w → Checks ps w → vanishes ps (shift i w) × Checks ps (shift i w)
    carry false w p = p .fst , p
    carry true w (_ , b , c) = b , c , silent ps w , silent ps w

    ready : ∀ k t → Checks ps (frame k t)
    next : ∀ k t → vanishes ps (frame (suc k) t) × Checks ps (frame (suc k) t)
    ready zero t = h t
    ready (suc k) t = next k t .snd
    next k t with reduce k t
    ... | i , u , e = subst (λ w → vanishes ps w × Checks ps w) (sym e)
      (carry i (frame k u) (ready k u))

opaque
  sound : ∀ k ps → (∀ u → Zero ps u) → ∀ t → parity (column k t) ps ≡ false
  sound k ps h t = cong (λ f → parity f ps) (funExt actual) ∙ Scan.next ps h k t .fst
    where
    actual : ∀ p → column k t p ≡ read (frame (suc k) t) p
    actual (plain a , plain b) = refl
    actual (up a , plain b) = refl
    actual (plain a , up b) = refl
    actual (up a , up b) = refl
