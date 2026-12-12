{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesKunnethComparison where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_; +-comm; inj-m+; inj-+m)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Data.FinData.Properties using (toℕ<n; inj-toℕ; fromℕ'; toFromId')
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.LowFiberConnectivity using (fiber-connected)
import Hopf.BoundedKunnethCupBasis as Cup
import Hopf.BoundedKunnethHomotopy as Homotopy
import Hopf.LowValuesKunnethBases as Bases
import Hopf.LowValuesKunnethConsumer as Consumer

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module B = Bases.Row j e positive short
  module C = Consumer.Row j e positive short
  open B.P.Lift using (a; X∙)

  private
    rearrange : (a e : ℕ) → (a + e) + a ≡ (a + a) + e
    rearrange a e = solveℕ!
    a-positive : 1 ≤ a
    a-positive = subst (1 ≤_) (sym (double-as-sum (pow2 j)))
      (≤-trans (pow2-positive j) ≤SumLeft)
    left right : Fin (suc e) → ℕ
    left s = a + (e ∸ toℕ s)
    right s = a + toℕ s
    balance : (s : Fin (suc e)) → (e ∸ toℕ s) + toℕ s ≡ e
    balance s = ≤-∸-+-cancel (pred-≤-pred (toℕ<n s))
    grade : (s : Fin (suc e)) → left s +' right s ≡ B.P.n
    grade s = C.grade (e ∸ toℕ s) (toℕ s) (balance s)
    left-injective : (s t : Fin (suc e)) → left s ≡ left t → s ≡ t
    left-injective s t p = inj-toℕ (inj-m+
      (balance s ∙ sym (balance t) ∙ cong (_+ toℕ t) (sym (inj-m+ p))))

    covered : (n : ℕ) → a ≤ n → n ≤ a + e → Σ[ s ∈ Fin (suc e) ] (left s ≡ n)
    covered n lo hi = index , degree
      where
      r : ℕ
      r = lo .fst
      offset : a + r ≡ n
      offset = +-comm a r ∙ lo .snd
      bound : r ≤ e
      bound = ≤-+-cancelˡ {k = a} (subst (_≤ a + e) (sym offset) hi)
      s : ℕ
      s = e ∸ r
      in-range : s < suc e
      in-range = suc-≤-suc (∸-≤ e r)
      index : Fin (suc e)
      index = fromℕ' (suc e) s in-range
      complementary : e ∸ s ≡ r
      complementary = inj-+m (≤-∸-+-cancel (∸-≤ e r)
        ∙ sym (+-comm r s ∙ ≤-∸-+-cancel bound))
      degree : left index ≡ n
      degree = cong (a +_) (cong (e ∸_) (toFromId' (suc e) s in-range) ∙ complementary) ∙ offset

  module Chosen (chosen : B.Bases) where
    module Catalogue = B.Catalogue chosen
    module Test = Cup.At X∙ (suc e) a B.P.n Catalogue.count left right
      (λ _ → ≤SumLeft) (λ _ → ≤-trans a-positive ≤SumLeft)
      (λ _ → ≤-trans a-positive ≤SumLeft) left-injective grade chosen Catalogue.index
    module Finish = Homotopy.At X∙ B.P.n a a e Catalogue.count a-positive
      (fiber-connected j a) (sym B.P.grade ∙ +'≡+ (a + e) a ∙ rearrange a e)
      (λ i → a + Catalogue.r i) (λ i → a + Catalogue.s i)
      (λ i → C.grade (Catalogue.r i) (Catalogue.s i) (Catalogue.balance i))
      (λ _ → ≤SumLeft) (λ i → ≤-+ˡ {k = a} (∸-≤ e (Catalogue.s i))) Catalogue.β

    opaque
      tests : Finish.SphereTests
      tests k lo hi = subst
        (λ n → isEquiv (ST.map {A = S₊∙ n →∙ Test.M.Coordinates} (Test.M.cup-model ∘∙_)))
        (covered (suc k) lo hi .snd) (Test.Row.equivalent (covered (suc k) lo hi .fst))

      comparison : Catalogue.Model.M.Comparison
      comparison = Finish.compare tests

  opaque
    coordinates : PT.∥ C.Coordinates ∥₁
    coordinates = PT.map (λ chosen → B.Catalogue.complete chosen (Chosen.comparison chosen)) B.bases
