{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedInitialProduct where

-- Prove the zeroth-page coordinate identity before substituting the
-- large geometric exact couples.  This is the actual flat root page.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedRootCycleQuotient as Flat

module At {ℓ : Level} {R : Ring ℓ}
  (C : Indexed.IndexedCouple R zero) (a k : ℕ) where
  private
    module P = Flat.Pages {R = R} C
    module A = P.At zero a k

  value : (x : A.Z.Carrier) → fst A.page x ≡ fst x
  value x = refl

module Product {ℓ : Level} {R : Ring ℓ}
  (C D T : Indexed.IndexedCouple R zero) (a b c k l m : ℕ) where
  private
    module W = Flat.Pages {R = R} C
    module V = Flat.Pages {R = R} D
    module Z = Flat.Pages {R = R} T

  initial : Bilinear {R = R} (W.Coordinate.Raw.Middle zero a k) (V.Coordinate.Raw.Middle zero b l)
    (Z.Coordinate.Raw.Middle zero c m)
    → Bilinear {R = R} (W.Coordinate.Raw.S.E zero a k) (V.Coordinate.Raw.S.E zero b l)
      (Z.Coordinate.Raw.S.E zero c m)
  initial p = p

module Representatives {ℓ : Level} {R : Ring ℓ}
  (C D T : Indexed.IndexedCouple R zero) (a b c k l m : ℕ)
  {LA LB LC : LeftModule R ℓ}
  (raw : Bilinear {R = R} LA LB LC)
  (u : LeftModuleHom LA (Flat.Pages.At.Z.module-of C zero a k))
  (v : LeftModuleHom LB (Flat.Pages.At.Z.module-of D zero b l))
  (w : LeftModuleHom LC (Flat.Pages.At.Z.module-of T zero c m))
  (initial : Bilinear {R = R} (Flat.Pages.Coordinate.Raw.Middle C zero a k)
    (Flat.Pages.Coordinate.Raw.Middle D zero b l) (Flat.Pages.Coordinate.Raw.Middle T zero c m))
  (restriction : ∀ x y → fst (fst w (Bilinear.value raw x y))
    ≡ Bilinear.value initial (fst (fst u x)) (fst (fst v y))) where
  result : ProductData {ℓ = ℓ} {R = R}
    {A = LA} {B = LB} {C = LC}
    {U = Flat.Pages.Coordinate.Raw.S.E C zero a k}
    {V = Flat.Pages.Coordinate.Raw.S.E D zero b l}
    {W = Flat.Pages.Coordinate.Raw.S.E T zero c m}
    (compLeftModuleHom u (Flat.Pages.At.page C zero a k))
    (compLeftModuleHom v (Flat.Pages.At.page D zero b l))
    (compLeftModuleHom w (Flat.Pages.At.page T zero c m)) raw
  result .ProductData.short-product = Product.initial {R = R} C D T a b c k l m initial
  result .ProductData.restrict-product x y = At.value {R = R} T c m (fst w (Bilinear.value raw x y))
    ∙ restriction x y
    ∙ cong₂ (Bilinear.value initial)
      (sym (At.value {R = R} C a k (fst u x))) (sym (At.value {R = R} D b l (fst v y)))
