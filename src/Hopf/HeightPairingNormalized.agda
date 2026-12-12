module Hopf.HeightPairingNormalized where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-comm; snotz; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; false≢true)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.ExpansionCoordinates
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.HeightInductionPairing using (oo; xo; eqb)
open import Hopf.RelationRows using (CompleteColon)
open import Hopf.RelationDefinitions using (total)
import Hopf.RelationRows as Rows
import Hopf.RelationGenerationCore as G
import Hopf.CriticalHeightCycle as Standard
import Hopf.HeightInductionAdem as Adem
import Hopf.CriticalBaseCycle as Base
import Hopf.CriticalBaseDifference as BaseDifference
import Hopf.CriticalLowerRows as LowerRows
import Hopf.CriticalFullRelation as Full
import Hopf.RelationTopRow as Top
import Hopf.SquareTwo as Two
import Hopf.HeightInductionSupport as Support
import Hopf.HeightInductionAction as Action
import Hopf.HeightPairingTotal as Pairing
import Hopf.HeightPairingRelations as Relations
import Hopf.HeightCycleFirst as First
import Hopf.SquareTwoTotal as T
open T using (embed; _⊞_)

private
  eq-hit : ∀ n → eqb n n ≡ true
  eq-hit n with discreteℕ n n
  ... | yes _ = refl
  ... | no absent = E.rec (absent refl)

  recover : ∀ b → true ⊕ b ≡ false → b ≡ true
  recover false path = E.rec (false≢true (sym path))
  recover true path = refl

  old-rows : ∀ k → 1 ≤ k → CompleteColon k
  old-rows zero large = E.rec (¬-<-zero large)
  old-rows (suc zero) large = Two.complete-one
  old-rows k@(suc (suc n)) large = Full.complete (LowerRows.prefix k)
    (Top.top-row k (suc-≤-suc (suc-≤-suc zero-≤)))

  standard-first : ∀ k large Z → First.first (Standard.At.vector k large Z) ≡ embed (Sq (pow2 (suc k)))
  standard-first k large Z = First.first-plus (plusCoords v₀ vk) vt ∙ cong₂ _⊞_
    (First.first-plus v₀ vk ∙ cong₂ _⊞_
      (First.first-singleton-zero {suc k} {suc (pow2 (suc k))} (pow2 (suc k)) (Sq (pow2 (suc k))) (+-comm (pow2 (suc k)) 1))
      (First.first-singleton-miss {suc k} {suc (pow2 (suc k))} k (suc (pow2 k)) D.c
        (λ p → ¬-<-zero (subst (2 ≤_) p large)))
      ∙ Space.runit T.space _)
    (First.first-singleton-miss {suc k} {suc (pow2 (suc k))} (suc k) 1 (Sq 1) snotz)
    ∙ Space.runit T.space _
    where
    module D = Adem.Height k large
    v₀ vk vt : L (suc k) (suc (pow2 (suc k)))
    v₀ = singleton 0 (pow2 (suc k)) (Sq (pow2 (suc k)))
    vk = singleton k (suc (pow2 k)) D.c
    vt = singleton (suc k) 1 (Sq 1)

  base-first : First.first Base.vector ≡ embed (Sq 4)
  base-first = First.first-plus (plusCoords v₀ v₁) v₂ ∙ cong₂ _⊞_
    (First.first-plus v₀ v₁ ∙ cong₂ _⊞_ (First.first-singleton-zero {2} {5} 4 (Sq 4) refl)
      (First.first-singleton-miss {2} {5} 1 3 (Sq 2 *A Sq 1) snotz)
      ∙ Space.runit T.space _)
    (First.first-singleton-miss {2} {5} 2 1 (Sq 1) snotz)
    ∙ Space.runit T.space _
    where
    v₀ v₁ v₂ : L 2 5
    v₀ = singleton 0 4 (Sq 4)
    v₁ = singleton 1 3 (Sq 2 *A Sq 1)
    v₂ = singleton 2 1 (Sq 1)

module At (j : ℕ) (Z : NormalizedFamily) (cert : Support.Height.FiniteAdem j) where
  module H = Action.Certified j cert
  module P = Pairing.Certified j cert
  module R = Relations.Certified j cert
  firstBit : T.Total → Bool
  firstBit x = P.entry x oo xo

  square-on : firstBit (embed (Sq (pow2 j))) ≡ true
  square-on = cong (λ v → v xo) (H.square-basis (pow2 j) (pow2-positive j) oo) ∙ eq-hit (pow2 j)

  cycle-zero : ∀ k → CompleteColon k → (v : Cycle k (total k))
    → pow2 k + pow2 k ≤ pow2 j → firstBit (First.first (fst v)) ≡ false
  cycle-zero k exact v small = sym
    (cong (λ w → firstBit (First.first w)) (snd result)
      ∙ cong firstBit (First.first-extend ≤-refl (fst v)))
    ∙ R.prefix-low k k ≤-refl Z (fst result) small
    where result = Rows.At.from-complete-cycle Z k exact k ≤-refl v

  compare : ∀ {k n} (v : Cycle k n) (standard chosen : L (suc k) n)
    → G.extend ≤-sucℕ (fst v) ≡ plusCoords standard chosen
    → firstBit (First.first (fst v)) ≡ false
    → firstBit (First.first standard) ≡ true
    → firstBit (First.first chosen) ≡ true
  compare v standard chosen extends vanishes on = recover _
    (cong (_⊕ firstBit (First.first chosen)) (sym on)
      ∙ sym (cong firstBit (First.first-plus standard chosen))
      ∙ sym (cong (λ w → firstBit (First.first w)) extends)
      ∙ cong firstBit (First.first-extend ≤-sucℕ (fst v)) ∙ vanishes)

-- Changing a normalized family only adds an old cycle. Its e₀ coefficient
-- is a sum of products with a positive right factor of degree below h.
normalized-bit : ∀ j (large : 2 ≤ j) Z (cert : Support.Height.FiniteAdem j) (gap : ¬ (j ≡ 1))
  → At.firstBit j Z cert (First.first (fst (cycles Z 0 j zero-≤ gap))) ≡ true
normalized-bit zero large Z cert gap = E.rec (¬-<-zero large)
normalized-bit (suc zero) large Z cert gap = E.rec (<-irrefl large)
normalized-bit 2 large Z cert gap = N.compare D.difference Base.vector _ D.difference-extends
  (N.cycle-zero 1 Two.complete-one D.difference ≤-refl) (cong N.firstBit base-first ∙ N.square-on)
  where
  module N = At 2 Z cert
  module D = BaseDifference.At Z gap
normalized-bit (suc (suc (suc k))) large Z cert gap = cong
  (λ g → N.firstBit (First.first (fst (cycles Z 0 (suc (suc (suc k))) zero-≤ g))))
  (isPropΠ (λ _ → E.isProp⊥) gap D.normalization-gap)
  ∙ N.compare D.difference D.vector _ D.difference-extends
    (N.cycle-zero (suc (suc k)) (old-rows (suc (suc k)) (suc-≤-suc zero-≤)) D.difference ≤-refl)
    (cong N.firstBit (standard-first (suc (suc k)) high Z) ∙ N.square-on)
  where
  high : 2 ≤ suc (suc k)
  high = suc-≤-suc (suc-≤-suc zero-≤)
  module N = At (suc (suc (suc k))) Z cert
  module D = Standard.At (suc (suc k)) high Z

normalized-coordinate : ∀ j (large : 2 ≤ j) Z (cert : Support.Height.FiniteAdem j) gap
  → Action.Certified.entry j cert
    (fst (cycles Z 0 j zero-≤ gap) 0 zero-≤ (pow2 j) (+-comm (pow2 j) 1)) oo xo ≡ true
normalized-coordinate j large Z cert gap = sym
  (cong (At.firstBit j Z cert)
    (First.first-coordinate (fst (cycles Z 0 j zero-≤ gap)) (pow2 j) (+-comm (pow2 j) 1)))
  ∙ normalized-bit j large Z cert gap
