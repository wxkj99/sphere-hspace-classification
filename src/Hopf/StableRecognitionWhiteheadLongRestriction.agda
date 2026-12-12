{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (≤SumRight; suc-≤-suc)
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethHomotopyGroups as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionLongRelativeLES as LES

module Pointwise (Y : Pointed₀) (a s : ℕ) where
  module W = Tower.At Y
  module L = Long.At Y Y

  high : ℕ
  high = suc (s + a)

  upper-trunc : Tr.∥ typ Y ∥ (suc high) → Tr.∥ typ Y ∥ (suc (suc a))
  upper-trunc = Tr.rec
    (Connectivity.raise (suc-≤-suc (suc-≤-suc (≤SumRight {n = a} {k = s})))
      (Tr.isOfHLevelTrunc (suc (suc a)))) Tr.∣_∣ₕ

  upper : W.space∙ high →∙ W.space∙ (suc a)
  fst upper (y , p) = y , cong upper-trunc p
  snd upper = refl

  trunc-composite : (z : Tr.∥ typ Y ∥ (suc high))
    → W.lower-trunc a (upper-trunc z) ≡ L.trunc-down a (suc s) z
  trunc-composite = Tr.elim
    (λ _ → isOfHLevelPath (suc high)
      (Connectivity.raise (suc-≤-suc (suc-≤-suc (≤SumRight {n = a} {k = s})))
        (isOfHLevelSuc (suc a) (Tr.isOfHLevelTrunc (suc a)))) _ _)
    (λ _ → refl)

  composite-value : (z : W.Space high)
    → W.transition a (fst upper z) ≡ fst (L.strict-down a (suc s)) z
  composite-value (y , p) r = y , (λ q → trunc-composite (p q) r)

module Sections (B : Type) (F : B → Type) (M a s n : ℕ) where
  module T = Tower.Sections B F M
  high : ℕ
  high = suc (s + a)

  upper : T.Stage high → T.Stage (suc a)
  upper u b = fst (Pointwise.upper (T.mapping b) a s) (u b)

  -- The target point of the generic actual LES square is exactly the
  -- original section-tower point, by computation at every b.
  module Actual = LES.Composite (T.Stage high) (T.Stage (suc a)) (T.Stage a)
    (T.point high) upper (T.transition a) n

  canonical-long : (T.Stage high , T.point high) →∙ (T.Stage a , T.point a)
  fst canonical-long u b = fst (Long.At.strict-down (T.mapping b) (T.mapping b) a (suc s)) (u b)
  snd canonical-long = refl

  composite-normalization : Actual.F.source ≡ canonical-long
  composite-normalization = ΣPathP
    (funExt (λ u → funExt λ b → Pointwise.composite-value (T.mapping b) a s (u b)) , refl)

  long-fiber-equivalence : fiber∙ Actual.F.source ≃∙ fiber∙ canonical-long
  long-fiber-equivalence = Square.pointed-path-equivalence
    (cong fiber∙ composite-normalization)

  -- Thus Actual.diagram is a genuine long/short section-tower diagram;
  -- its image-of-restriction = liftable-cycle theorem is inherited from
  -- the actual LES, with no supplied j/k squares or exactness clauses.
  open Actual public using (diagram; to-cycles; onto; actual-image-criterion)
