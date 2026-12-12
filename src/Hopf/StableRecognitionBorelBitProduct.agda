{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelBitProduct where

-- The existing recursive binary product is exactly the finite
-- commutative-monoid product of its selected bits.  Unselected bits
-- contribute the actual cohomology unit, not a degree-only zero.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Vec.Base using ([]; _∷_; lookup)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import LW.CohBase using (H)
open import Hopf.StableRecognitionBorelBinary using (Digits)
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionBorelSquarefree as Squarefree
import Hopf.StableRecognitionFiniteCommutativeProducts as Products

module At (X : Type) where
  private
    module T = Total.On X
    module P = Powers.Powers X
    module V = Squarefree.Evaluation X
    module F = Products.Over T.Total T.one T._⊗_ (λ a b c → sym (T.mul-assoc a b c))
      T.mul-comm T.unit-mul T.mul-unit

  choose : Bool → T.Total → T.Total
  choose false value = T.one
  choose true value = value

  product = F.product

  shifted : ∀ {t d} (s : ℕ) (bs : Digits t) (a : H d X)
    → V.product s bs a ≡ product t (λ j →
        choose (lookup (Fin.SumFin→FinData j) bs)
          (T.embed (P.dyadic (Digit.toℕ (Fin.SumFin→FinData j) + s) d a)))
  shifted s [] a = refl
  shifted {suc t} {d} s (false ∷ bs) a =
    shifted (suc s) bs a
    ∙ cong (product t) (funExt λ j → cong
        (λ e → choose (lookup (Fin.SumFin→FinData j) bs) (T.embed (P.dyadic e d a)))
        (+-suc (Digit.toℕ (Fin.SumFin→FinData j)) s))
    ∙ sym (T.unit-mul _)
  shifted {suc t} {d} s (true ∷ bs) a =
    cong (T.embed (P.dyadic s d a) T.⊗_)
      (shifted (suc s) bs a
        ∙ cong (product t) (funExt λ j → cong
            (λ e → choose (lookup (Fin.SumFin→FinData j) bs) (T.embed (P.dyadic e d a)))
            (+-suc (Digit.toℕ (Fin.SumFin→FinData j)) s)))

  value : ∀ {t d} (bs : Digits t) (a : H d X)
    → V.product zero bs a ≡ product t (λ j →
        choose (lookup (Fin.SumFin→FinData j) bs)
          (T.embed (P.dyadic (Digit.toℕ (Fin.SumFin→FinData j)) d a)))
  value {t} {d} bs a = shifted zero bs a
    ∙ cong (product t) (funExt λ j → cong
        (λ e → choose (lookup (Fin.SumFin→FinData j) bs) (T.embed (P.dyadic e d a)))
        (+-zero (Digit.toℕ (Fin.SumFin→FinData j))))
