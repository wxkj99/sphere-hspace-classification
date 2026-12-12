{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelCanonicalAdjacent where

-- Put the canonical length-one relative pairing on the ACTUAL
-- adjacent arrows, using the displayed short-path equivalences.
-- The original four-cell pairing is carried through the same maps.
-- Its two basic inputs are computed before taking any pi group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberPathConnect as PathConnect
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadCanonicalRestriction as Restriction
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionWhiteheadOneFiberConnect as One
import Hopf.StableRecognitionWhiteheadDoubleConnect as Double
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Original
import Hopf.StableRecognitionWhiteheadActualFirstConnect as Comparison

private
  forward : {X Y : Pointed₀} (f g : X →∙ Y) (p : f ≡ g)
    → ≃∙map (Square.pointed-path-equivalence (cong fiber∙ p)) ∘∙ Boundary.basic f
      ≡ Boundary.basic g
  forward {X} {Y} f g p = J
    (λ g p → ≃∙map (Square.pointed-path-equivalence (cong fiber∙ p)) ∘∙ Boundary.basic f
      ≡ Boundary.basic g)
    (cong (_∘∙ Boundary.basic f)
      (cong ≃∙map (JRefl (λ Z _ → fiber∙ f ≃∙ Z) (idEquiv _ , refl)))
      ∙ ∘∙-idʳ (Boundary.basic f)) p

module At (A : Type) (M N a v : ℕ) where
  private
    b = suc v
    module C = Cube.At A M N a b 1
    module P = Relative.First A M N a v 0
    module O = Original.At A M N a b 1
    module R = One.Right A M N a v 0
    module D = Double.At A M N a v 0
    module I = Restriction.At (Mapping.Mapping A M) a 0
    module J = Restriction.At (Mapping.Mapping A N) b 0
    module K = Restriction.At (Mapping.Mapping A (M + N)) C.c 0
    module BI = Boundary.Strict (typ (C.P.Left.space∙ (suc a)))
      (typ (C.P.Left.space∙ a)) (pt (C.P.Left.space∙ (suc a))) (fst C.i)
    module BJ = Boundary.Strict (typ (C.P.Right.space∙ (suc b)))
      (typ (C.P.Right.space∙ b)) (pt (C.P.Right.space∙ (suc b))) (fst C.j)
    module BK = Boundary.Strict (typ C.C₁) (typ C.C₀) (pt C.C₁) (fst C.s)

  LowerLeft LowerRight LowerTarget : Pointed₀
  LowerLeft = C.P.Left.space∙ a
  LowerRight = C.P.Right.space∙ b
  LowerTarget = C.C₀

  left-arrow : C.P.Left.space∙ (suc a) →∙ LowerLeft
  left-arrow = C.P.Left.transition∙ a

  right-arrow : C.P.Right.space∙ (suc b) →∙ LowerRight
  right-arrow = C.P.Right.transition∙ b

  target-arrow : C.P.Target.space∙ (suc C.c) →∙ LowerTarget
  target-arrow = C.P.Target.transition∙ C.c

  Left Right Target : Pointed₀
  Left = fiber∙ left-arrow
  Right = fiber∙ right-arrow
  Target = fiber∙ target-arrow

  left-coordinate : fiber∙ C.i ≃∙ Left
  left-coordinate = Square.pointed-path-equivalence (cong fiber∙ I.short-path)

  right-coordinate : fiber∙ C.j ≃∙ Right
  right-coordinate = Square.pointed-path-equivalence (cong fiber∙ J.short-path)

  target-coordinate : fiber∙ C.s ≃∙ Target
  target-coordinate = Square.pointed-path-equivalence (cong fiber∙ K.short-path)

  private
    inputs = ≃∙map (invEquiv∙ left-coordinate) ⋀→∙ ≃∙map (invEquiv∙ right-coordinate)
    output = Ω→ (≃∙map target-coordinate)

  pairing original : Left ⋀∙ Right →∙ Ω Target
  pairing = output ∘∙ (P.pairing ∘∙ inputs)
  original = output ∘∙ (O.relative-pairing ∘∙ inputs)

  comparison : original ≡ pairing
  comparison = cong (λ h → output ∘∙ (h ∘∙ inputs))
    (Comparison.At.comparison A M N a v 0)

  left-basic : ≃∙map (invEquiv∙ left-coordinate) ∘∙ Boundary.basic left-arrow ≡ P.connect
  left-basic = PathConnect.backward C.i left-arrow I.short-path ∙ BI.basic-normalization

  right-basic : ≃∙map (invEquiv∙ right-coordinate) ∘∙ Boundary.basic right-arrow ≡ R.connect
  right-basic = PathConnect.backward C.j right-arrow J.short-path ∙ BJ.basic-normalization

  target-basic : ≃∙map target-coordinate ∘∙ R.target-connect ≡ Boundary.basic target-arrow
  target-basic = cong (≃∙map target-coordinate ∘∙_) (sym BK.basic-normalization)
    ∙ forward C.s target-arrow K.short-path

  double-loop : Ω LowerLeft ⋀∙ Ω LowerRight →∙ Ω (Ω LowerTarget)
  double-loop = D.double-loop

  opaque
    double-connect : pairing ∘∙ (Boundary.basic left-arrow ⋀→∙ Boundary.basic right-arrow)
      ≡ Ω→ (Boundary.basic target-arrow) ∘∙ double-loop
    double-connect =
        ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) (λ x y →
          cong (λ xy → fst output (fst P.pairing (inr xy)))
            (λ i → fst (left-basic i) x , fst (right-basic i) y))
      ∙ cong (output ∘∙_) D.double-connect
      ∙ sym (∘∙-assoc output (Ω→ R.target-connect) double-loop)
      ∙ cong (_∘∙ double-loop)
          (sym (Ω→∘∙ (≃∙map target-coordinate) R.target-connect)
            ∙ cong Ω→ target-basic)

    original-double-connect : original ∘∙
        (Boundary.basic left-arrow ⋀→∙ Boundary.basic right-arrow)
      ≡ Ω→ (Boundary.basic target-arrow) ∘∙ double-loop
    original-double-connect =
      cong (_∘∙ (Boundary.basic left-arrow ⋀→∙ Boundary.basic right-arrow)) comparison
        ∙ double-connect
