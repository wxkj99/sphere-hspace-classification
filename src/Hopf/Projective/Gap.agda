{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Gap where

-- On the fiber of xʰ all smaller powers survive. Translation by its class
-- fixes x^(2h+e) for 0 < e < 2h only if e = h.
open import Hopf.Projective.Base hiding (extend)
import Cubical.HITs.Truncation as Tr
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Hopf.Projective.Powers

private
  module Reduce (h : ℕ) (Inv : ℕ → Type)
      (divide : ∀ n → Inv (h + n) → Inv n)
      (small : ∀ r → 0 < r → r < h → ¬ Inv r) where

    residue : ∀ e → 0 < e → e < h + h → ¬ (e ≡ h) → ¬ Inv e
    residue e pos bound ne p with splitℕ-≤ h e
    ... | inr r = small e pos r p
    ... | inl (zero , q) = ne (sym q)
    ... | inl (suc t , q) = small (suc t) zero-<suc
      (≤-+-cancelʳ {k = h} (subst (λ i → i < h + h) (sym q) bound))
      (divide (suc t) (subst Inv (sym q ∙ +-comm (suc t) h) p))

    off : ∀ e → 0 < e → e < h + h → ¬ (e ≡ h) → ¬ Inv ((h + h) + e)
    off e p b ne f = residue e p b ne (divide e
      (divide (h + e) (subst Inv (sym (+-assoc h h e)) f)))

module Test (j : ℕ) (ρ : RP → K (pow2 j)) (rep : ST.∣ ρ ∣₂ ≡ x (pow2 j))
    (shift : ∀ q → ρ q ≡ O (pow2 j) → ∀ a → ρ (E._+ₖ_ {G = ℤ/2} {1} a q) ≡ ρ a) where
  h = pow2 j
  C = Σ[ a ∈ RP ] ρ a ≡ O h

  extend : ∀ {X : Type} r → r ≤ h → isOfHLevel (suc r) X → (f : RP → X) (b : X)
    → (∀ (c : C) → f (fst c) ≡ b) → f ≡ (λ _ → b)
  extend r le l f b p = funExt λ a → Tr.rec {n = r} (isOfHLevelPath' r l (f a) b)
    (λ t → p (a , t)) (fst (lower-connectivity le (isConnectedPath h (isConnectedEM h) (ρ a) (O h))))

  module Shift (R : Type) (c : R → C) where
    U = RP × R
    open On U
    open Gr U
    z : U → RP
    z u = fst (c (snd u))

    τ : U → RP
    τ u = E._+ₖ_ {G = ℤ/2} {1} (fst u) (z u)

    vanish : power h z ≡ zeroH h
    vanish = cong (pull h z) (sym rep) ∙ cong ST.∣_∣₂ (funExt λ u → snd (c (snd u)))

    Inv : ℕ → Type
    Inv n = power n τ ≡ power n fst

    fixed : Inv h
    fixed = cong (pull h τ) (sym rep) ∙ cong ST.∣_∣₂
      (funExt λ u → shift (z u) (snd (c (snd u))) (fst u)) ∙ cong (pull h fst) rep

    cancel : ∀ n a b → tag h (power h τ) • tag n a ≡ tag h (power h fst) • tag n b → a ≡ b
    cancel n a b p = Over.regular R h n a b
      (cong (λ v → tag h v • tag n a) (sym fixed) ∙ p)

    high : ∀ n → power (h + n) z ≡ zeroH (h + n)
    high n = same (sym (product h n z) ∙ cong (λ a → tag h a • tag n (power n z)) vanish
      ∙ cong (tag _) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} h n (power n z))
      ∙ cong (λ i → tag i (zeroH i)) (+'≡+ h n))

    divide : ∀ n → Inv (h + n) → Inv n
    divide n p = cancel n _ _ (product h n τ ∙ cong (tag _) p ∙ sym (product h n fst))

  open Shift C (λ u → u) public

  private
    low : ∀ r → r < h → (a : H r RP) → pull r (λ (c : C) → fst c) a ≡ zeroH r → a ≡ zeroH r
    low r le = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f q →
      PT.rec (ST.squash₂ _ _) (λ u → cong ST.∣_∣₂ (extend (suc r) le (hLevelEM ℤ/2 r) f (O r) (funExt⁻ u)))
        (Iso.fun ST.PathIdTrunc₀Iso q)

    small : ∀ r → 0 < r → r < h → ¬ Inv r
    small r pos bound p = nonzero r (low r bound (x r) lost)
      where
      s : C → U
      s c = O 1 , c
      lost : pull r (λ (c : C) → fst c) (x r) ≡ zeroH r
      lost = sym (pull-compose r τ s (x r)) ∙ cong (pull r s) p
        ∙ pull-compose r fst s (x r) ∙ const-zero {X = C} r pos (O 1) (x r)

  open Reduce h Inv divide small public using (off)
