{-# OPTIONS --safe #-}
module Hopf.CriticalHeightAlgebraBit where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.ExpansionCoordinates
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.HeightInductionPairing using (oo; ot; xt; basis)
open import Hopf.HeightCycleFold
open import Hopf.RelationPeak using (pad)
import Hopf.HeightInductionSupport as Support
import Hopf.HeightInductionAction as Action
import Hopf.HeightPairingTotal as Pairing
import Hopf.HeightPairingVanishing as Vanishing
import Hopf.HeightCycleFirst as First
import Hopf.CriticalHeightAlgebra as Algebra
import Hopf.SquareTwoTotal as T
open T using (Total; embed; _⊞_; _⋆_)

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) (cert : Support.Height.FiniteAdem j) where
  module A = Algebra.At j large Z
  module F = First.At j large Z
  module P = Pairing.Certified j cert
  module V = Vanishing.Certified j large cert
  module H = Action.Certified j cert
  module M = A.M
  module S = A.S
  module Fold = WithUnit false _⊕_ (λ _ → refl) ⊕-identityʳ
  h = pow2 j
  h₂ = pow2 (suc j)

  terminal : Total → Bool
  terminal x = P.entry x oo xt

  private
    one-gone : ∀ x → terminal (embed (Sq 1) ⋆ x) ≡ false
    one-gone x = cong (λ v → v xt)
      (P.action-mul (embed (Sq 1)) x (basis oo) ∙ V.one-zero (P.action x (basis oo)))

    middle : ∀ x → terminal (embed (Sq h) ⋆ x) ≡ P.entry x oo ot
    middle x = cong (λ v → v xt) (P.action-mul (embed (Sq h)) x (basis oo))
      ∙ V.middle-terminal (P.action x (basis oo))

    standard-form : F.oldOf (M.U S.vector)
      ≡ (embed (Sq h₂ *A Sq h₂)) ⊞ (embed (Sq 1) ⋆ F.oldOf (M.row (suc j) ≤-refl))
    standard-form = F.U-old-plus _ _
      ∙ cong₂ _⊞_
        (F.U-old-plus _ _ ∙ cong₂ _⊞_
          (F.U-old-singleton {suc h₂} 0 h₂ (Sq h₂) zero-≤ (+-comm h₂ 1)
            ∙ cong (embed (Sq h₂) ⋆_) (F.row-zero zero-≤))
          (F.U-old-singleton {suc h₂} j (suc h) F.D.c ≤-sucℕ refl
            ∙ cong (embed F.D.c ⋆_) (F.row-middle ≤-sucℕ))
          ∙ Space.runit T.space (embed (Sq h₂ *A Sq h₂)))
        (F.U-old-singleton {suc h₂} (suc j) 1 (Sq 1) ≤-refl refl)

    standard-bit : terminal (F.oldOf (M.U S.vector)) ≡ true
    standard-bit = cong terminal standard-form
      ∙ cong₂ _⊕_ V.double-square (one-gone (F.oldOf (M.row (suc j) ≤-refl)))

    pad-outside : ∀ {n} (v : L j n) r le → ¬ (r ≤ j) → ∀ d p → pad v r le d p ≡ zeroOp
    pad-outside v r le absent d p with ≤Dec r j
    ... | no _ = refl
    ... | yes bound = E.rec (absent bound)

    coefficient-positive : ∀ r → r ≤ j → ∀ d → d + pow2 r ≡ suc h → 0 < d
    coefficient-positive r bound zero p = E.rec (<-irrefl (subst (_≤ h) p (pow2-mono bound)))
    coefficient-positive r bound (suc d) p = zero-<suc

    coefficient-small : ∀ r d → d + pow2 r ≡ suc h → d ≤ h
    coefficient-small r d p = pred-≤-pred
      (subst (_≤ suc h) (+-comm d 1)
        (subst (d + 1 ≤_) p (≤-+ˡ {k = d} (pow2-positive r))))

    middle-cell : ∀ r le → P.entry (F.oldOf (M.cell (fst A.padded₀) r le)) oo ot ≡ false
    middle-cell r le = choose-row (≤Dec r j)
      where
      choose-row : Dec (r ≤ j) → P.entry (F.oldOf (M.cell (fst A.padded₀) r le)) oo ot ≡ false
      choose-row (no absent) = cong (λ x → P.entry x oo ot)
        (F.old-cell-zero (fst A.padded₀) r le (pad-outside (fst A.z₀) r le absent))
      choose-row (yes bound) = cong (λ x → P.entry x oo ot) (F.old-cell (fst A.padded₀) r le)
        ∙ choose-degree (≤Dec (pow2 r) (suc h))
        where
        choose-degree : (choice : Dec (pow2 r ≤ suc h))
          → P.entry (F.cellAt (fst A.padded₀) r le choice) oo ot ≡ false
        choose-degree (no _) = refl
        choose-degree (yes (d , p)) = cong (λ v → v ot)
          (P.action-mul (embed (fst A.padded₀ r le d p)) (F.oldOf (M.row r le)) (basis oo))
          ∙ V.small-to-ot (coefficient-positive r bound d p) (coefficient-small r d p)
            (fst A.padded₀ r le d p) (P.action (F.oldOf (M.row r le)) (basis oo))

    middle-bit : terminal (embed (Sq h) ⋆ F.oldOf (M.U (fst A.padded₀))) ≡ false
    middle-bit = middle (F.oldOf (M.U (fst A.padded₀)))
      ∙ cong (λ x → P.entry x oo ot) (F.U-old (fst A.padded₀))
      ∙ fold-map (λ x → P.entry x oo ot) _⊞_ _⊕_ (λ _ _ → refl) (suc j)
        (λ r le → F.oldOf (M.cell (fst A.padded₀) r le))
      ∙ Fold.fold-zero (suc j) _ middle-cell

  opaque
    old-bit : terminal (First.first A.oldPart) ≡ true
    old-bit = cong terminal (F.old-first A.Zexpr)
      ∙ cong₂ _⊕_ (cong₂ _⊕_ standard-bit
        (cong terminal (F.old-cast A.middle-degree (M.scale (Sq h) (M.U (fst A.padded₀))))
          ∙ middle-bit))
        (one-gone (F.oldOf (M.U (fst A.paddedd))))
