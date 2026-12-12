{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedInitialProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedRestrictionOpaque as Restriction
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw
import Hopf.StableRecognitionIndexedInitialProduct as Initial

-- The induction starts with the already specified actual adjacent
-- product.  The actual zeroth root-page projection is fst; hence the
-- actual root-cycle product already has the required page formula.
-- Its later identification with ordinary cup is a separate theorem.
module At (B : Type) (F : B → Type) (M N a b k l w v : ℕ)
  (left-stage : suc w ≡ a) (right-stage : suc v ≡ b) where
  private
    c = a + b + zero
    m = k + l + zero + 3
    module R = Restriction.At B F M N zero a b k l w v left-stage right-stage
    module WM = Bridge.Sections B F M
    module VM = Bridge.Sections B F N
    module TM = Bridge.Sections B F (M + N)
    module W = WM.At zero a k
    module V = VM.At zero b l
    module T = TM.At zero c m
    module Original = Raw.Sections.Product B F M N zero a b k l
    module W0 = Initial.At {R = Integral.ℤRing} WM.P.initial a k
    module V0 = Initial.At {R = Integral.ℤRing} VM.P.initial b l
    module T0 = Initial.At {R = Integral.ℤRing} TM.P.initial c m
    module P0 = Initial.Product {R = Integral.ℤRing}
      WM.P.initial VM.P.initial TM.P.initial a b c k l m
    module Representatives = Initial.Representatives {R = Integral.ℤRing}
      WM.P.initial VM.P.initial TM.P.initial a b c k l m
      {LA = W.Diagram.L} {LB = V.Diagram.L} {LC = T.Diagram.L}
      Original.product W.representative V.representative T.representative R.initial R.restriction

  result : ProductData {R = Integral.ℤRing}
    {A = W.Diagram.L} {B = V.Diagram.L} {C = T.Diagram.L}
    {U = WM.P.E zero a k} {V = VM.P.E zero b l} {W = TM.P.E zero c m}
    W.to-page V.to-page T.to-page Original.product
  result = Representatives.result

  product : Bilinear {R = Integral.ℤRing}
    (WM.P.E zero a k) (VM.P.E zero b l) (TM.P.E zero c m)
  product = ProductData.short-product result

  cycles-page : (x : W.Page.Z.Carrier) (y : V.Page.Z.Carrier)
    → fst T.Page.page (Bilinear.value R.product x y)
      ≡ Bilinear.value product (fst W.Page.page x) (fst V.Page.page y)
  cycles-page x y = T0.value (Bilinear.value R.product x y)
    ∙ R.underlying-product x y
    ∙ cong₂ (Bilinear.value product) (sym (W0.value x)) (sym (V0.value y))

  on-long : (x : fst W.Diagram.L) (y : fst V.Diagram.L)
    → fst T.to-page (Bilinear.value Original.product x y)
      ≡ Bilinear.value product (fst W.to-page x) (fst V.to-page y)
  on-long = ProductData.restrict-product result
