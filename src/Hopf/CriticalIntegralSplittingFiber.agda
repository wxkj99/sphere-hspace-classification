{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralSplittingFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso; isOfHLevel×)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; cong-∙∙)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected using (isConnected; isConnectedRetract)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import LW.CohBase using (H; pullH)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.FiberComparison using (lower-connectivity)
open import Hopf.LoopingAction using (τ; τ-pointed)
import Hopf.CriticalLoopBoundary as Boundary
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralFiberInclusion as Inclusion
import Hopf.CriticalIntegralSplitting as Split
import Hopf.CriticalIntegralConnectivity as Connected
import Hopf.CriticalIntegralSplittingFiberTools as Tools
import Hopf.CriticalIntegralSplittingFiberEncoding as Encoding
import Hopf.CriticalIntegralSplittingFiberLower as Lower
import Hopf.CriticalIntegralSplittingFiberStage as Stage
import Hopf.FiberFiniteEM as Finite

private
  to-first : Split.X →∙ Split.Y
  to-first .fst z = fst z , snd z .fst
  to-first .snd = refl
  first-inclusion : Ω (EM∙ ℤ/2 6) →∙ Split.Y
  first-inclusion = Boundary.include (Loop.square∙ 3 3) , fst (Boundary.boundary (Loop.square∙ 3 3))
  first-projection : Ω (Maps.Column 3) →∙ Ω (EM∙ ℤ/2 6)
  first-projection = Ω→ (Encoding.first 3)
  double : typ (Maps.Column 1) → typ (Ω (Ω (Maps.Column 3)))
  double z = fst (Ω→ (Maps.E 2)) (fst (Maps.E 1) z)
  double-first : typ (Maps.Column 1) → typ (Ω (Ω (EM∙ ℤ/2 6)))
  double-first z = fst (Ω→ first-projection) (double z)

  Y-connected : isConnected 3 (typ Split.Y)
  Y-connected = isConnectedRetract 3
    (λ y → Iso.inv Split.first-stage (y , 0ₖ 6))
    (λ z → fst (Iso.fun Split.first-stage z))
    (λ y → cong fst (Iso.sec Split.first-stage (y , 0ₖ 6)))
    (lower-connectivity (1 , refl) (Connected.connected 3))

  column-connected : isConnected 5 (typ (Maps.Column 1))
  column-connected = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso 5)
    (isOfHLevel× 0 (isConnectedEM {G' = ℤ/2} 4)
      (lower-connectivity (1 , refl) (isConnectedEM {G' = ℤ/2} 5)))

  opaque
    projection-normalized : (g : typ (Ω (Maps.Column 3)))
      → fst first-projection g ≡ cong fst g
    projection-normalized g = sym (λ i → doubleCompPath-filler refl (cong fst g) refl i)

    inclusion-first : PT.∥ to-first ∘∙ Maps.include∙ 3 ≡ first-inclusion ∘∙ first-projection ∥₁
    inclusion-first = Tools.merely-pointed Y-connected
      (to-first ∘∙ Maps.include∙ 3) (first-inclusion ∘∙ first-projection) (funExt λ g → ΣPathP (refl ,
      cong-∙ fst (snd (Maps.primary 3)) g
        ∙ cong (snd (Loop.square∙ 3 3) ∙_) (sym (projection-normalized g))))

module Chosen (point : Split.FirstPoint) (null : Split.LoopNull) where
  module C = Split.Chosen point null
  private
    module T = Tools.LoopFiber (EM∙ ℤAbGroup 3) (EM∙ ℤ/2 6) (Loop.square∙ 3 3) null
      (lower-connectivity (3 , refl) (isConnectedEM {G' = ℤ/2} 6))
    first-loop : typ Split.G → typ (Ω (Split.Y ×∙ EM∙ ℤ/2 6))
    first-loop = fst (Ω→ (≃∙map C.first-equivalence))
    opaque
      first-loop-projection : (g : typ Split.G) → cong fst (first-loop g) ≡ fst (Ω→ to-first) g
      first-loop-projection g = cong-∙∙ fst (sym (snd C.first-equivalence))
        (cong (Iso.fun Split.first-stage) g) (snd C.first-equivalence)

    loop-first-fiber : typ (Maps.Column 1) → typ (Ω Split.Y)
    loop-first-fiber z = fst (Ω→ to-first) (Inclusion.fiber z)
    middle-stage : H 4 (typ (Maps.Column 1))
    middle-stage = ST.∣ (λ z → snd (Iso.fun (Split.second-stage null) (loop-first-fiber z))) ∣₂
    raw-coordinate : typ (Ω Split.Y) → typ (Ω (Ω (EM∙ ℤ/2 6)))
    raw-coordinate = Split.SecondCoordinates.coordinate null
    middle-raw : H 4 (typ (Maps.Column 1))
    middle-raw = ST.∣ (λ z → Encoding.double-decode 4 (raw-coordinate (loop-first-fiber z))) ∣₂

    opaque
      coordinate-match : (g : typ (Ω Split.Y)) → raw-coordinate g ≡ T.coordinate g
      coordinate-match g = refl

  opaque
    bottom : pullH 2 Inclusion.fiber C.x ≡ zeroH 2
    bottom = Finite.connected-zero 1 4 (Maps.Column 1) column-connected (1 , refl)
      (pullH 2 Inclusion.fiber C.x)

  private
    opaque
      middle-first-class : pullH 4 Inclusion.fiber C.a ≡ middle-stage
      middle-first-class = C.middle-pull (typ (Maps.Column 1)) Inclusion.fiber loop-first-fiber
        (λ z → first-loop-projection (Inclusion.fiber z))
    opaque
      middle-second-class : middle-stage ≡ middle-raw
      middle-second-class = Stage.pull null
        (typ (Maps.Column 1)) loop-first-fiber
    opaque
      middle-third-class : middle-raw ≡ ST.∣ fst ∣₂
      middle-third-class = PT.rec (ST.squash₂ _ _) finish inclusion-first
        where
        finish : to-first ∘∙ Maps.include∙ 3 ≡ first-inclusion ∘∙ first-projection
          → middle-raw ≡ ST.∣ fst ∣₂
        finish path = cong ST.∣_∣₂ (funExt λ z → cong (Encoding.double-decode 4)
            (coordinate-match (loop-first-fiber z)))
          ∙ cong ST.∣_∣₂ (funExt λ z → cong (λ t → Encoding.double-decode 4 (T.coordinate t))
            (sym (Ω→∘ to-first (Maps.include∙ 3) (double z))
              ∙ cong (λ f → fst (Ω→ f) (double z)) path
              ∙ Ω→∘ first-inclusion first-projection (double z)))
          ∙ T.coordinate-class (Encoding.double-decode 4) double-first
          ∙ cong ST.∣_∣₂ (funExt Encoding.first-decoded)

  opaque
    middle : pullH 4 Inclusion.fiber C.a ≡ ST.∣ fst {A = typ (EM∙ ℤ/2 4)} {B = λ _ → typ (EM∙ ℤ/2 5)} ∣₂
    middle = middle-first-class ∙ middle-second-class ∙ middle-third-class

  private
    prefix : typ (Ω (EM∙ ℤ/2 7))
    prefix = Split.first-stage-path (pt Split.X)
    last-projection : typ (Ω (Maps.Column 3)) → typ (Ω (EM∙ ℤ/2 7))
    last-projection g = cong snd g

    opaque
      first-stage-translation : (g : typ (Ω (Maps.Column 3)))
        → Split.first-stage-path (Maps.include 3 g) ≡ prefix ∙ last-projection g
      first-stage-translation g = cong
          (λ q → Split.first-stage-path (0ₖ {G = ℤAbGroup} 3 , (λ i → fst ((snd (Maps.primary 3) ∙ g) i)) , q))
          (cong-∙ snd (snd (Maps.primary 3)) g)
        ∙ Split.first-stage-action (0ₖ {G = ℤAbGroup} 3)
          (λ i → fst ((snd (Maps.primary 3) ∙ g) i)) (snd (Loop.square∙ 4 3)) (last-projection g)

    opaque
      last-restriction : pullH 6 (Maps.include 3) C.β
        ≡ τ (Maps.Column 3) 6 ST.∣ fst (Encoding.last 3) ∣₂
      last-restriction = cong ST.∣_∣₂ (funExt λ g → Split.first-stage-second (Maps.include 3 g)
          ∙ cong (Iso.inv (Encoding.field-loop 6)) (first-stage-translation g))
        ∙ Tools.translate-class (EM∙ ℤ/2 7)
            (lower-connectivity (5 , refl) (isConnectedEM {G' = ℤ/2} 7))
            (Iso.inv (Encoding.field-loop 6)) prefix last-projection
        ∙ sym (τ-pointed (Maps.Column 3) 6 (Encoding.last 3)
          ∙ cong ST.∣_∣₂ (funExt λ g → cong (Iso.inv (Encoding.field-loop 6))
            (sym (λ i → doubleCompPath-filler refl (cong snd g) refl i))))

  opaque
    last : pullH 5 Inclusion.fiber C.b ≡ ST.∣ snd {A = typ (EM∙ ℤ/2 4)} {B = λ _ → typ (EM∙ ℤ/2 5)} ∣₂
    last = cong (pullH 5 Inclusion.fiber) C.last-coordinate
      ∙ Lower.from-restriction C.β last-restriction
