{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralSplittingFiberLower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (H; pullH)
open import Hopf.LoopingAction using (τ; τ-pull)
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralSplittingFiberEncoding as Encoding

fiber : typ (Maps.Column 1) → typ (Ω (Loop.Space 3))
fiber z = fst (Ω→ (Maps.include∙ 3))
  (fst (Ω→ (Maps.E 2)) (fst (Maps.E 1) z))

private
  opaque
    reindex : (v : H 5 (typ (Ω (Loop.Space 3)))) → pullH 5 fiber v
      ≡ pullH 5 (fst (Maps.E 1)) (pullH 5 (fst (Ω→ (Maps.E 2)))
          (pullH 5 (fst (Ω→ (Maps.include∙ 3))) v))
    reindex = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

opaque
  from-restriction : (β : H 6 (typ (Loop.Space 3)))
    → pullH 6 (Maps.include 3) β
      ≡ τ (Maps.Column 3) 6 ST.∣ fst (Encoding.last 3) ∣₂
    → pullH 5 fiber (τ (Loop.Space 3) 5 β)
      ≡ ST.∣ fst (Encoding.last 1) ∣₂
  from-restriction β restricted = reindex (τ (Loop.Space 3) 5 β)
    ∙ cong (λ v → pullH 5 (fst (Maps.E 1)) (pullH 5 (fst (Ω→ (Maps.E 2))) v))
        (sym (τ-pull (Maps.include∙ 3) 5 β)
          ∙ cong (τ (Ω (Maps.Column 3)) 5) restricted)
    ∙ cong (pullH 5 (fst (Maps.E 1)))
        (sym (τ-pull (Maps.E 2) 5
          (τ (Maps.Column 3) 6 ST.∣ fst (Encoding.last 3) ∣₂)))
    ∙ cong (λ v → pullH 5 (fst (Maps.E 1)) (τ (Maps.Column 2) 5 v))
        (Encoding.lower-last 2)
    ∙ Encoding.lower-last 1
