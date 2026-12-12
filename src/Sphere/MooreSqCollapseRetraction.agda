{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqCollapseRetraction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.RPn using (RP²; point; line; square)
open import Cubical.HITs.S2 using (S²; S²∙; base; surf)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Sphere.MooreSqTop using (collapse; collapse∙)

-- A coefficient-space splitting, rather than a splitting of spaces.
-- No normalization of the chosen inversion homotopy is assumed.
module Retraction {ℓ : Level} {Y : Type ℓ}
  (inversion : (y : Y) (p : y ≡ y) → p ≡ sym p) where

  private
    translate : (y : Y) (p : y ≡ y)
      → ((y ≡ y) , p) →∙ ((y ≡ y) , refl)
    translate y p = (sym p ∙_) , lCancel p

    -- Carry a loop based at p to a loop based at refl.
    translate-loop : (y : Y) (p : y ≡ y)
      → p ≡ p → Path (y ≡ y) refl refl
    translate-loop y p = fst (Ω→ (translate y p))

  opaque
    -- The homogeneous-path lemma supplies the pointed coherence; this
    -- is not an inference from equality of endpoints of a square.
    translate-refl : (y : Y) (q : Path (y ≡ y) refl refl)
      → translate-loop y refl q ≡ q
    translate-refl y q = cong (λ t → fst (Ω→ t) q)
      (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ p → sym (lUnit p))))
      ∙ sym (rUnit q)

    cancel-correction : {Z : Type ℓ} {z : Z} (q c : z ≡ z)
      → (q ∙ c) ∙ sym (refl ∙ c) ≡ q
    cancel-correction q c =
      cong ((q ∙ c) ∙_) (cong sym (sym (lUnit c)))
      ∙ sym (assoc q c (sym c))
      ∙ cong (q ∙_) (rCancel c)
      ∙ sym (rUnit q)

  private
    close : (y : Y) (p : y ≡ y) → p ≡ sym p
      → Path (y ≡ y) refl refl
    close y p q = translate-loop y p (q ∙ sym (inversion y p))

    corrected : (y : Y) (p : y ≡ y) → p ≡ sym p
      → Path (y ≡ y) refl refl
    corrected y p q = close y p q ∙ sym (close y refl refl)

  opaque
    -- The entire surf cube.  Subtracting close y refl refl is essential:
    -- inversion y refl need not be the constant square.
    corrected-refl : (y : Y) (q : Path (y ≡ y) refl refl)
      → corrected y refl q ≡ q
    corrected-refl y q =
      cong₂ (λ u v → u ∙ sym v)
        (translate-refl y (q ∙ sym (inversion y refl)))
        (translate-refl y (refl ∙ sym (inversion y refl)))
      ∙ cancel-correction q (sym (inversion y refl))

  retract : (RP² → Y) → S² → Y
  retract f base = f point
  retract f (surf i j) =
    corrected (f point) (cong f line) (cong (cong f) square) i j

  -- Kept transparent so its constant base component can be used by the
  -- pointed section below.  The heavy surf cube is opaque.
  retract-collapse : (g : S² → Y) → retract (g ∘ collapse) ≡ g
  retract-collapse g i base = g base
  retract-collapse g i (surf j k) =
    corrected-refl (g base) (cong (cong g) surf) i j k

  retract∙ : (y : Y) → ((RP² , point) →∙ (Y , y)) → (S²∙ →∙ (Y , y))
  retract∙ y f = retract (fst f) , snd f

  opaque
    retract-collapse∙ : (y : Y) (g : S²∙ →∙ (Y , y))
      → retract∙ y (g ∘∙ collapse∙) ≡ g
    retract-collapse∙ y g =
      cong {B = λ _ → S²∙ →∙ (Y , y)}
        (λ p → retract (fst g ∘ collapse) , p)
        (sym (lUnit (snd g)))
      ∙ (λ i → retract-collapse (fst g) i , snd g)
