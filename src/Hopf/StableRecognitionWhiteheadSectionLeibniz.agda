{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionLeibniz where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (Bool; false; true; not)
open import Cubical.Algebra.Group using (GroupStr)
open import Cubical.Algebra.AbGroup using (Group→AbGroup)
open import Cubical.Algebra.Module using (LeftModule; LeftModuleHom; compLeftModuleHom)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; π-comm)
import Cubical.Homotopy.Group.LES as LES
open import Hopf.StableRecognitionBilinear using (Bilinear)
import Hopf.StableRecognitionBilinear as Bilinear
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as Raw
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadSectionBoundary as Space
import Hopf.StableRecognitionWhiteheadSectionBoundaryProduct as Boundary
import Hopf.StableRecognitionWhiteheadShiftedBoundaryProducts as Shifted
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionIntegralModules as Integers
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLoopSignHomotopy as Involution
import Hopf.StableRecognitionIntegralSignCoordinates as Signs

-- The ORIGINAL strict-section relative product satisfies a complete
-- integral signed boundary formula.  It is assembled from actual maps,
-- actual LES boundaries, and the exact degree/stage LinearIso values.
-- Passing to characteristic two is a later operation on actual pages.
module At (B : Type) (F : B → Type) (M N w v u : ℕ)
  (range : 3 ≤ suc w + suc v) (n m : ℕ) where
  private
    a = suc w
    b = suc v
    t = suc u
  module X = Sections.Layer B F M a t
  module Y = Sections.Layer B F N b t
  module Z = Sections.Layer B F (M + N) (a + b) t
  module D = Space.At B F M N a v u range
  module P = Boundary.At B F M N a v u range (suc n) (suc m)
  module S = Shifted.At B F M N w v u range n m

  Target : LeftModule Integers.ℤRing ℓ-zero
  Target = Integral.π-module D.Target P.Left.degree

  target-differential : LeftModuleHom (Integral.π-module Z.layer P.Original.degree) Target
  target-differential = compLeftModuleHom
    (Integers.linear (πHom (suc P.Original.degree) D.include))
    (Integers.linear
      {A = Group→AbGroup (πGr (suc P.Original.degree) D.Stage) (π-comm P.Original.degree)}
      {B = Group→AbGroup (πGr (suc P.Left.degree) D.Target) (π-comm P.Left.degree)}
      (LES.πLES.B→fib D.transition (suc P.Left.degree)))

  left-differential : LeftModuleHom (Integral.π-module X.layer (suc n))
    (Integral.π-module S.L.S.X.layer n)
  left-differential = compLeftModuleHom
    (Integers.linear (πHom (suc (suc n)) P.include-left))
    (Integers.linear
      {A = Group→AbGroup (πGr (suc (suc n)) S.L.S.LeftBase) (π-comm (suc n))}
      {B = Group→AbGroup (πGr (suc n) S.L.S.X.layer) (π-comm n)}
      (LES.πLES.B→fib S.L.S.X.section-transition (suc n)))

  right-differential : LeftModuleHom (Integral.π-module Y.layer (suc m))
    (Integral.π-module S.R.S.Y.layer m)
  right-differential = compLeftModuleHom
    (Integers.linear (πHom (suc (suc m)) P.include-right))
    (Integers.linear
      {A = Group→AbGroup (πGr (suc (suc m)) S.R.S.RightBase) (π-comm (suc m))}
      {B = Group→AbGroup (πGr (suc m) S.R.S.Y.layer) (π-comm m)}
      (LES.πLES.B→fib S.R.S.Y.section-transition (suc m)))

  signs : Raw.Signs
  signs .Raw.Signs.result = Sign.odd (suc P.Left.degree)
  signs .Raw.Signs.left = not S.left-sign
  signs .Raw.Signs.right = S.right-sign

  private
    G = πGr (suc P.Left.degree) D.Target
    module G = GroupStr (snd G)
    module σ = Raw.Signs signs

    module-sign : (negative : Bool) (x : fst G)
      → Sign.sign negative G x ≡ fst (Bilinear.sign negative Target) x
    module-sign false x = refl
    module-sign true x = refl

  opaque
    formula : (x : fst (Integral.π-module X.layer (suc n)))
      (y : fst (Integral.π-module Y.layer (suc m)))
      → fst target-differential (P.Original.product x y)
        ≡ Sign.sign σ.result G
          (G._·_
            (Sign.sign σ.left G
              (Bilinear.value S.left-product (fst left-differential x) y))
            (Sign.sign σ.right G
              (Bilinear.value S.right-product x (fst right-differential y))))
    formula x y = P.boundary x y
      ∙ cong (Sign.sign σ.result G)
        (cong₂ G._·_
          (cong G.inv (S.left (fst (πHom (suc (suc n)) P.include-left) x) y)
           ∙ Signs.negate S.left-sign G
             (Bilinear.value S.left-product (fst left-differential x) y))
          (S.right x (fst (πHom (suc (suc m)) P.include-right) y)))

    signed-equation : (x : fst (Integral.π-module X.layer (suc n)))
      (y : fst (Integral.π-module Y.layer (suc m)))
      → Sign.sign σ.result G (fst target-differential (P.Original.product x y))
        ≡ G._·_
          (Sign.sign σ.left G (Bilinear.value S.left-product (fst left-differential x) y))
          (Sign.sign σ.right G (Bilinear.value S.right-product x (fst right-differential y)))
    signed-equation x y = cong (Sign.sign σ.result G) (formula x y)
      ∙ Involution.involutive σ.result G _

    leibniz : (x : fst (Integral.π-module X.layer (suc n)))
      (y : fst (Integral.π-module Y.layer (suc m)))
      → Raw.Equation Target signs
        (fst target-differential (P.Original.product x y))
        (Bilinear.value S.left-product (fst left-differential x) y)
        (Bilinear.value S.right-product x (fst right-differential y))
    leibniz x y = sym (module-sign σ.result (fst target-differential (P.Original.product x y)))
      ∙ signed-equation x y
      ∙ cong₂ G._·_
        (module-sign σ.left (Bilinear.value S.left-product (fst left-differential x) y))
        (module-sign σ.right (Bilinear.value S.right-product x (fst right-differential y)))
