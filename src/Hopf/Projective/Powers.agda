{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Powers where

open import Topology
open import Cubical.Data.Fin using (fzero; fone)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using (HⁿRP∞≅ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Rings.RPinf public
  using (eRP∞^-comp; eRP∞^-isGen) renaming (eRP∞^ to x)
open import LW.CohBase using (SqH-top)
open import LW.StableAlgebra using (raise; pull-cup)
open import LW.Division using (RP; cancel)
open import Hopf.PrimaryFiber using (H; ι; pull)
open import Hopf.Squares
open import Hopf.Grading using (module Gr)

module Degree (n : ℕ) where
  private
    R = HⁿRP∞≅ℤ/2 n
    Jₙ = fst R
    nil : Iso.inv Jₙ fzero ≡ zeroH n
    nil = IsGroupHom.pres1 (snd (invGroupIso R))

  opaque
    nonzero : ¬ (x n ≡ zeroH n)
    nonzero p = snotz (cong fst (isoFunInjective (invIso Jₙ) fone fzero
      (eRP∞^-isGen n ∙ p ∙ sym nil)))

    cases : ∀ y → (y ≡ zeroH n) ⊎ (y ≡ x n)
    cases y = subst (λ a → (a ≡ zeroH n) ⊎ (a ≡ x n)) (Iso.ret Jₙ y)
      (ℤ/2-elim {A = λ b → (Iso.inv Jₙ b ≡ zeroH n) ⊎ (Iso.inv Jₙ b ≡ x n)}
        (inl nil) (inr (eRP∞^-isGen n)) (Iso.fun Jₙ y))

open Degree public

opaque
  generator : x 1 ≡ ι 1
  generator = transportRefl _ ∙ Gr.same RP (Gr.comm RP (Gr.tag RP 1 (ι 1)) (Gr.tag RP 0 (x 0))
    ∙ cong (Gr.tag RP 1) (Cup.1ₕ-⌣ {G'' = ℤ/2Ring} 1 (ι 1)))

  square : ∀ n → sqClass n n (x n) ≡ x (n + n)
  square n = subst (λ d → componentH n d (x n) ≡ x d) (+'≡+ n n)
    (SqH-top n (x n) ∙ eRP∞^-comp n n)

timesAlong : ∀ {X : Type} d n (f : X → RP) → H n X → H (d + n) X
timesAlong zero n f h = h
timesAlong (suc d) n f h = raise (d + n) (pull 1 f (ι 1)) (timesAlong d n f h)

times : ∀ {X : Type} d n → H n (RP × X) → H (d + n) (RP × X)
times d n = timesAlong d n fst

module On (X : Type) where
  open Gr X

  power : ∀ n → (X → RP) → H n X
  power n f = pull n f (x n)

  opaque
    product : ∀ a b f → tag a (power a f) • tag b (power b f) ≡ tag (a + b) (power (a + b) f)
    product a b f = cong (tag _) (sym (pull-cup a b f (x a) (x b))
        ∙ cong (pull _ f) (eRP∞^-comp a b))
      ∙ cong (λ i → tag i (power i f)) (+'≡+ a b)

    multiple : ∀ d n f y → tag (d + n) (timesAlong d n f y) ≡ tag d (power d f) • tag n y
    multiple zero n f y = cong (tag n) (sym (Cup.1ₕ-⌣ {G'' = ℤ/2Ring} n y))
    multiple (suc d) n f y = r1 (d + n) (pull 1 f (ι 1)) (timesAlong d n f y)
      ∙ cong₂ _•_ (cong (tag 1) (cong (pull 1 f) (sym generator))) (multiple d n f y)
      ∙ sym (assoc (tag 1 (power 1 f)) (tag d (power d f)) (tag n y))
      ∙ cong (_• tag n y) (product 1 d f)

module Over (X : Type) where
  open Gr (RP × X)
  open On (RP × X)

  opaque
    divide : ∀ d n (a b : H n (RP × X)) → times d n a ≡ times d n b → a ≡ b
    divide zero n a b p = p
    divide (suc d) n a b p = divide d n a b (cancel (d + n) _ _ p)

  opaque
    regular : ∀ d n a b → tag d (power d fst) • tag n a ≡ tag d (power d fst) • tag n b
      → a ≡ b
    regular d n a b p = divide d n a b (same (multiple d n fst a ∙ p ∙ sym (multiple d n fst b)))
