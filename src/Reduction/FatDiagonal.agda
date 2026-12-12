{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Reduction.FatDiagonal where

open import Cubical.Foundations.Prelude hiding (I)
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib; cfcod)

-- §4 of analysis/08-finite-defect-and-boundary.md.
-- The left nullhomotopy is retained; the right one is adjusted, not retained.
-- The splitting is r (g c) ≡ c, with no compatibility assumption on HA and HB.
split-pushout-null :
  {A B C Y : Type₀}
  (f : C → A) (g : C → B)
  (r : B → C) (ret : (c : C) → r (g c) ≡ c)
  (u : Pushout f g → Y) (y0 : Y)
  (HA : (a : A) → u (inl a) ≡ y0)
  (HB : (b : B) → u (inr b) ≡ y0)
  → (x : Pushout f g) → u x ≡ y0
split-pushout-null {B = B} {C = C} f g r ret u y0 HA HB = null
  where
  p : (c : C) → u (inl (f c)) ≡ u (inr (g c))
  p c = cong u (push c)

  K : (c : C) → u (inr (g c)) ≡ y0
  K c = sym (p c) ∙ HA (f c)

  κ : C → y0 ≡ y0
  κ c = sym (HB (g c)) ∙ K c

  HB′ : (b : B) → u (inr b) ≡ y0
  HB′ b = HB b ∙ κ (r b)

  right-adjust : (c : C) → HB′ (g c) ≡ K c
  right-adjust c =
    cong (λ z → HB (g c) ∙ κ z) (ret c)
    ∙ compPathl-cancel (HB (g c)) (K c)

  null : (x : Pushout f g) → u x ≡ y0
  null (inl a) = HA a
  null (inr b) = HB′ b
  null (push c i) =
    (compPath-filler' (sym (p c)) (HA (f c))
      ▷ sym (right-adjust c)) i

-- Stock cofiber: its push runs from the basepoint to the codomain image.
Cof : {A B : Type₀} → (A → B) → Type₀
Cof f = cofib f

-- §5: generic geometry of the three fat-diagonal faces.
module _ (E : Type₀) (o : E) where
  E³ : Type₀
  E³ = E × E × E

  baseLeg : E → E × E
  baseLeg r = o , r

  D12 : Type₀
  D12 = Pushout baseLeg baseLeg

  d12 : D12 → E³
  d12 (inl (q , r)) = o , q , r
  d12 (inr (p , r)) = p , p , r
  d12 (push r i) = o , o , r

  -- The wedge is explicitly the pushout of the two basepoint inclusions.
  I : Type₀
  I = Pushout {A = Unit} (λ _ → o) (λ _ → o)

  inc : I → D12
  inc (inl t) = inl (t , t)
  inc (inr t) = inr (t , t)
  inc (push tt i) = push o i

  ret : D12 → I
  ret (inl (q , r)) = inl q
  ret (inr (p , r)) = inr p
  ret (push r i) = push tt i

  retinc : (t : I) → ret (inc t) ≡ t
  retinc (inl t) = refl
  retinc (inr t) = refl
  retinc (push tt i) = refl

  to3 : I → E × E
  to3 (inl t) = o , t
  to3 (inr t) = t , t
  to3 (push tt i) = o , o

  face3 : E × E → E³
  face3 (p , q) = p , q , q

  comparison : (t : I) → face3 (to3 t) ≡ d12 (inc t)
  comparison (inl t) = refl
  comparison (inr t) = refl
  comparison (push tt i) = refl

  D : Type₀
  D = Pushout to3 inc

  dmap : D → E³
  dmap (inl pq) = face3 pq
  dmap (inr t) = d12 t
  dmap (push t i) = comparison t i

  module _ {Y : Type₀} (y0 : Y) (F : E³ → Y)
    (H0 : (q r : E) → F (o , q , r) ≡ y0)
    (H1 : (p r : E) → F (p , p , r) ≡ y0)
    (H2 : (p q : E) → F (p , q , q) ≡ y0)
    where

    -- Retain H0 and adjust the right-side H1, using the retraction snd.
    boundary12Null : (t : D12) → F (d12 t) ≡ y0
    boundary12Null =
      split-pushout-null baseLeg baseLeg snd (λ r → refl)
        (λ t → F (d12 t)) y0
        (λ { (q , r) → H0 q r })
        (λ { (p , r) → H1 p r })

    -- Retain H2 and adjust the right-side assembled boundary12Null.
    -- No retention of all three input nullhomotopies is claimed.
    boundaryNull : (t : D) → F (dmap t) ≡ y0
    boundaryNull =
      split-pushout-null to3 inc ret retinc
        (λ t → F (dmap t)) y0
        (λ { (p , q) → H2 p q }) boundary12Null

    residual : Cof dmap → Y
    residual (inl tt) = y0
    residual (inr v) = F v
    residual (push t i) = sym (boundaryNull t) i

    residual-agrees : (v : E³) → residual (cfcod dmap v) ≡ F v
    residual-agrees v = refl

-- Only boundary nullity and the residual map are constructed here.
-- Neither nullity of residual nor an equivalence of Cof dmap with a sphere
-- is asserted.
