{-# OPTIONS --safe #-}
module Hopf.CriticalHeightAlgebra where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-assoc; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2)
open import Hopf.ExpansionCoordinates
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.RelationPeak using (pad; pad-low; pad-boundary)
open import Hopf.RelationDefinitions hiding (distinguished)
open import Hopf.RelationRows using (Colon)
open import Hopf.HeightInductionAdem using (module Height)
import Hopf.HeightCycleExpansion as Coordinates
import Hopf.HeightInductionMatrix as Matrix
import Hopf.CriticalHeightCycle as Standard
import Hopf.RelationRows as Rows
import Hopf.RelationGenerationCore as G
import Hopf.SquareTwoTotal as T
open T using (embed; embed-zero; embed-add; embed-cast; embed-injective; _⊞_; _⋆_)

-- The algebraic comparison expression lives in L_j plus its exceptional
-- row. Its exceptional coefficient cancels, leaving an actual old cycle.
module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  module M = Matrix.At j large Z
  module C = Coordinates.At j large Z
  module S = Standard.At j large Z
  module R = Rows.At Z (suc j)
  open Height j large using (h; c)
  h₂ = pow2 (suc j)
  q = total (suc j)

  gap₀ : ¬ (j ≡ 1)
  gap₀ p = <-irrefl (subst (2 ≤_) p large)

  gapdiag : ¬ (j ≡ suc j)
  gapdiag p = <-irrefl (subst (suc j ≤_) (sym p) ≤-refl)

  z₀ : Cycle j (suc h)
  z₀ = cycles Z 0 j zero-≤ gap₀

  zd : Cycle j h₂
  zd = cycles Z j j ≤-refl gapdiag

  padded₀ : Cycle (suc j) (suc h)
  padded₀ = pad (fst z₀) , pad-boundary (fst z₀) ∙ snd z₀

  paddedd : Cycle (suc j) h₂
  paddedd = pad (fst zd) , pad-boundary (fst zd) ∙ snd zd

  middle-degree : h + (suc h + h₂) ≡ q
  middle-degree = +-suc h (h + h₂) ∙ cong suc (+-assoc h h h₂)

  Zexpr : M.Target q
  Zexpr = M.sum
    (M.sum (M.U S.vector)
      (subst M.Target middle-degree (M.scale (Sq h) (M.U (fst padded₀)))))
    (M.scale (Sq 1) (M.U (fst paddedd)))

  private
    first-star : C.starOf (M.U S.vector) ≡ embed c
    first-star = C.U-star S.vector (suc h) refl ∙ cong embed
      (cong₂ _+A_
        (cong₂ _+A_
          (singleton-miss {suc j} 0 h₂ (Sq h₂) j ≤-sucℕ (suc h) refl
            (λ p → ¬-<-zero (subst (2 ≤_) (sym p) large)))
          (singleton-hit {suc j} j (suc h) c ≤-sucℕ refl)
          ∙ Space.unit (opSpace (suc h)) c)
        (singleton-miss {suc j} (suc j) 1 (Sq 1) j ≤-sucℕ (suc h) refl
          (λ p → <-irrefl (subst (suc j ≤_) p ≤-refl)))
        ∙ Space.runit (opSpace (suc h)) c)

    middle-star : C.starOf (M.U (fst padded₀)) ≡ embed (Sq 1)
    middle-star = C.U-star (fst padded₀) 1 refl ∙ cong embed
      (pad-low (fst z₀) j ≤-refl ≤-sucℕ 1 refl
        ∙ leading Z 0 j zero-≤ gap₀)

    last-star : C.starOf (M.U (fst paddedd)) ≡ embed (Sq h)
    last-star = C.U-star (fst paddedd) h refl ∙ cong embed
      (pad-low (fst zd) j ≤-refl ≤-sucℕ h refl
        ∙ leading Z j j ≤-refl gapdiag)

  opaque
    star-vanishes : C.starOf Zexpr ≡ T.z
    star-vanishes = cong₂ _⊞_
      (cong₂ _⊞_ first-star
        (C.star-cast middle-degree (M.scale (Sq h) (M.U (fst padded₀)))
          ∙ cong (embed (Sq h) ⋆_) middle-star))
      (cong (embed (Sq 1) ⋆_) last-star)
      ∙ cong (λ x → (embed c ⊞ x) ⊞ embed (Sq 1 *A Sq h))
        (sym (embed-cast (+-comm h 1) (Sq h *A Sq 1)))
      ∙ sym (embed-add (c +A subst Op (+-comm h 1) (Sq h *A Sq 1)) (Sq 1 *A Sq h)
        ∙ cong (_⊞ embed (Sq 1 *A Sq h)) (embed-add c (subst Op (+-comm h 1) (Sq h *A Sq 1))))
      ∙ cong embed M.star-cancels ∙ embed-zero (suc h)

    expression-closed : embed (M.∂ Zexpr) ≡ T.z
    expression-closed = embed-add _ _ ∙ cong₂ _⊞_
      (embed-add _ _ ∙ cong₂ _⊞_ (C.U-closed S.standard)
        (C.boundary-cast middle-degree (M.scale (Sq h) (M.U (fst padded₀)))
          ∙ cong (embed (Sq h) ⋆_) (C.U-closed padded₀)) ∙ T.unit T.z)
      (cong (embed (Sq 1) ⋆_) (C.U-closed paddedd)) ∙ T.unit T.z

  oldPart : L j q
  oldPart = C.oldPart Zexpr

  starPart : C.Star q
  starPart = C.starPart Zexpr

  starPart-zero : ∀ d p → starPart d p ≡ zeroOp
  starPart-zero = C.star-zero Zexpr star-vanishes

  opaque
    actualclosed : boundary oldPart ≡ zeroOp
    actualclosed = embed-injective
      (sym (Space.runit T.space (embed (boundary oldPart)))
        ∙ cong (embed (boundary oldPart) ⊞_)
          (cong (_⋆ embed (Sq h *A Sq h₂)) (sym star-vanishes))
        ∙ sym (C.boundary-split Zexpr) ∙ expression-closed ∙ sym (embed-zero q))

  Zprime : Cycle j q
  Zprime = oldPart , actualclosed

  distinguished : J (suc j)
  distinguished = pairJ 0 j zero-≤ ≤-sucℕ gap₀

  gamma-balance : (h + h₂) + weight distinguished ≡ q
  gamma-balance = +-suc (h + h₂) h ∙ cong suc
    (sym (+-assoc h h₂ h) ∙ cong (h +_) (+-comm h₂ h) ∙ +-assoc h h h₂)

  gamma-degree : bDegree (suc j) distinguished ≡ h + h₂
  gamma-degree = Cubical.Data.Nat.inj-+m {m = weight distinguished}
    (balance (suc j) distinguished ∙ sym gamma-balance)

  module Expansion (col : Colon (suc j)) where
    result : Σ[ a ∈ Coefficients (suc j) ]
      (R.prefixSum a j ≤-sucℕ ≡ G.extend ≤-sucℕ oldPart)
    result = fst raw , cong (R.prefixSum (fst raw) j) (isProp≤ ≤-sucℕ (<-weaken ≤-refl))
      ∙ snd raw ∙ cong (λ le → G.extend le oldPart) (isProp≤ (<-weaken ≤-refl) ≤-sucℕ)
      where raw = R.from-colon-cycle col j ≤-refl Zprime

    coefficients : Coefficients (suc j)
    coefficients = fst result

    expands : R.prefixSum coefficients j ≤-sucℕ ≡ G.extend ≤-sucℕ oldPart
    expands = snd result

    Gamma : Op (h + h₂)
    Gamma = subst Op gamma-degree (coefficients distinguished)
