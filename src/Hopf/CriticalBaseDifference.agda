{-# OPTIONS --safe #-}
module Hopf.CriticalBaseDifference where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (predℕ; snotz)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates using (plusCoords; boundary-plus)
open import Hopf.RelationDefinitions using (Coefficients; relationSum; scaled; pickJ)
import Hopf.CriticalBaseCycle as Base
import Hopf.RelationGenerationCore as G
import Hopf.RelationRows as R
import Hopf.SquareTwo as Two

module At (Z : NormalizedFamily) (gap : ¬ (2 ≡ 1)) where
  private
    chosen = cycles Z 0 2 zero-≤ gap
    vector = plusCoords Base.vector (fst chosen)
    closed : boundary vector ≡ zeroOp
    closed = boundary-plus Base.vector (fst chosen)
      ∙ cong₂ _+A_ Base.closed (snd chosen) ∙ Q.eq/ _ _ (aUnit nul)
    top : vector 2 ≤-refl 1 refl ≡ zeroOp
    top = cong₂ _+A_ Base.standard-leading (leading Z 0 2 zero-≤ gap) ∙ Q.eq/ _ _ (char2 (sq 1))
    top-zero : G.TopZero vector
    top-zero d p = subst (λ z → vector 2 ≤-refl (fst z) (snd z) ≡ zeroOp)
      (isProp≤ (1 , refl) (d , p)) top

  difference : Cycle 1 5
  difference = G.restrict vector , G.restrict-cycle vector closed top-zero

  difference-extends : G.extend ≤-sucℕ (fst difference) ≡ vector
  difference-extends = G.restore vector top-zero

  module Rows = R.At Z 1
  -- The base change of normalization has a fully proved G expansion.
  -- It uses only Sq¹ and Sq² exactness, independently of theorem B's
  -- remaining higher-generator dual exactness.
  generated : Σ[ a ∈ Coefficients 1 ]
    (Rows.prefixSum a 1 ≤-refl ≡ G.extend ≤-refl (fst difference))
  generated = Rows.from-complete-cycle Two.complete-one 1 ≤-refl difference

  private
    row : ∀ (a : Coefficients 1) j → j ≤ 1 → L 1 5
    row a j w l u d p = fold≤ j _+A_
      (λ i h → pickJ 1 zeroOp (λ t → scaled Z a t l u d p) i j h w)

    row-end : ∀ a → relationSum Z a ≡ Rows.prefixSum a 1 ≤-refl
    row-end a i l u d p = G.fold-cong 1 _ _ (λ j w → cong (λ y → row a j y l u d p)
      (isProp≤ w (≤-trans w ≤-refl))) i

    extend-self : (v : L 1 5) → G.extend ≤-refl v ≡ v
    extend-self v i l h d p = cell l h d p i
      where
      cell : ∀ l h d p → G.extend ≤-refl v l h d p ≡ v l h d p
      cell l h d p with ≤Dec l 1
      ... | yes a = cong (λ h → v l h d p) (isProp≤ a h)
      ... | no bad = Cubical.Data.Empty.rec (bad h)

  -- Actual full relation-sum equality, ready for bar evaluation.
  relation : Σ[ a ∈ Coefficients 1 ] (relationSum Z a ≡ fst difference)
  relation = fst generated , row-end (fst generated) ∙ snd generated ∙ extend-self (fst difference)

  upper-relation : G.extend ≤-sucℕ (relationSum Z (fst relation)) ≡ vector
  upper-relation = cong (G.extend ≤-sucℕ) (snd relation) ∙ difference-extends
