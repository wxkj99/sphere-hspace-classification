{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFixedOffsetPairing where

-- Fold the actual M+M target to a fixed M by the SAME inverse page
-- family.  This transports an already supplied genuine signed pairing
-- and its next-page identity; it does not assert the pending geometric
-- signed laws.  No offset-multiplicativity premise is needed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Inverse
import Hopf.StableRecognitionSignedPairingPostcompose as Transport

module At (B : Type) (F : B → Type) (M s p q : ℕ)
  (c : Coordinates M (suc s) p q) where
  private
    module Low = Grid.At.Step B F M s p q c
    module High = Grid.At.Step B F (M + M) s p q (Shift.shift M c)
    module I = Inverse.At B F M M
    module S = I.Step s p q c

  module Given {W V : Window {R = Integral.ℤRing}}
    (raw : SignedPairing W V High.Concrete.actual-window) where
    private
      module P = Transport.At raw S.window-map
      module Before = FromSigned raw

    pairing : SignedPairing W V Low.Concrete.actual-window
    pairing = P.pairing

    private
      module After = FromSigned pairing

    center-value : ∀ x y → Bilinear.value (SignedPairing.center-center pairing) x y
      ≡ fst (I.map s p q) (Bilinear.value (SignedPairing.center-center raw) x y)
    center-value x y = refl

    -- The three signed identities of this object are genuine laws of
    -- the fixed-M differential.  The adjacent products use incoming /
    -- outgoing restrictions of I.map, not unrelated local inverses.
    cycle-square : ∀ x y → fst S.H.cycle-map (Bilinear.value Before.cycle-product x y)
      ≡ Bilinear.value After.cycle-product x y
    cycle-square = P.cycle-square

    homology-square : ∀ x y → fst S.H.homology-map (Bilinear.value Before.homology-product x y)
      ≡ Bilinear.value After.homology-product x y
    homology-square = P.homology-square

    next-product : Bilinear Before.HW.H-module Before.HV.H-module
      (Grid.At.page B F M (suc s) p q)
    next-product = postcompose Before.homology-product
      (compLeftModuleHom (fst (fst S.source-next) , snd S.source-next) (I.map (suc s) p q))

    next-formula : ∀ x y
      → fst (fst S.target-next) (Bilinear.value After.homology-product x y)
        ≡ Bilinear.value next-product x y
    next-formula x y = cong (fst (fst S.target-next)) (sym (homology-square x y))
      ∙ sym (S.next-square (Bilinear.value Before.homology-product x y))

    -- A geometric next-product with its actual native H formula is
    -- carried to exactly that product followed by the next inverse.
    module WithNext
      (raw-next : Bilinear Before.HW.H-module Before.HV.H-module
        (Grid.At.page B F (M + M) (suc s) p q))
      (raw-next-formula : ∀ x y
        → fst (fst S.source-next) (Bilinear.value Before.homology-product x y)
          ≡ Bilinear.value raw-next x y) where

      product : Bilinear Before.HW.H-module Before.HV.H-module
        (Grid.At.page B F M (suc s) p q)
      product = postcompose raw-next (I.map (suc s) p q)

      homology-is-next : ∀ x y
        → fst (fst S.target-next) (Bilinear.value After.homology-product x y)
          ≡ Bilinear.value product x y
      homology-is-next x y = next-formula x y
        ∙ cong (fst (I.map (suc s) p q)) (raw-next-formula x y)
