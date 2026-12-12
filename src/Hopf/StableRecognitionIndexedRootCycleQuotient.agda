{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedRootCycleQuotient where

-- Z_s and B_s now use only finite composites of the original tower
-- transitions. Their native quotient is the actual indexed E_s.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.TwoTermNativeHomology
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedCycleQuotient as Nested
import Hopf.StableRecognitionIndexedRootCycleCoordinates as Coordinates
import Hopf.StableRecognitionImagePullback as Pullback
import Hopf.StableRecognitionQuotientPresentation as Quotient

module Pages {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module Old = Nested.Pages C
  module Coordinate = Coordinates.Coordinates C
  open Coordinate using (module Raw; module Root; source-coordinate;
    boundary-transition; cycle-transition; boundary-kernel; cycle-image)

  module At (s a k : ℕ) where
    module Actual = Old.At s a k
    module Z = Pullback.Pullback (cycle-transition s a k) (Raw.root-k s a k)

    kernel-complex : TwoTerm R
    kernel-complex .TwoTerm.C₁ = Raw.Source s a k
    kernel-complex .TwoTerm.C₀ = Root.Target s a (suc k)
    kernel-complex .TwoTerm.differential = boundary-transition s a k

    module K = NativeHomology kernel-complex

    j-cycle : LeftModuleHom (Raw.Source s a k) Z.module-of
    j-cycle = Z.restrict (Raw.root-j s a k)
      (λ x → PT.∣ LeftModuleStr.0m (snd (Root.Source s (suc (s + a)) k)) ,
        IsLeftModuleHom.pres0 (snd (cycle-transition s a k)) ∙ sym (Raw.root-j-k s a k x) ∣₁)

    boundary : LeftModuleHom K.H₁-module Z.module-of
    boundary = compLeftModuleHom K.cycle-inclusion j-cycle

    boundary-complex : TwoTerm R
    boundary-complex .TwoTerm.C₁ = K.H₁-module
    boundary-complex .TwoTerm.C₀ = Z.module-of
    boundary-complex .TwoTerm.differential = boundary

    module Q = NativeHomology boundary-complex

    to-nested : LeftModuleHom Z.module-of (Raw.Z.module-of s a k)
    to-nested = Raw.Z.restrict s a k Z.inclusion
      (λ x → invEq (cycle-image s a k (fst x)) (snd x))

    from-nested : LeftModuleHom (Raw.Z.module-of s a k) Z.module-of
    from-nested = Z.restrict (Raw.Z.inclusion s a k)
      (λ x → fst (cycle-image s a k (fst x)) (snd x))

    kernel-to-nested : K.H₁ → Raw.K.H₁ s a k
    kernel-to-nested (x , px) = x , invEq (boundary-kernel s a k x) px

    kernel-from-nested : Raw.K.H₁ s a k → K.H₁
    kernel-from-nested (x , px) = x , fst (boundary-kernel s a k x) px

    page : LeftModuleHom Z.module-of (Raw.S.E s a k)
    page = compLeftModuleHom to-nested Actual.page

    onto : isSurjection (fst page)
    onto y = PT.map (λ { (x , px) → fst from-nested x ,
      cong (fst Actual.page) (Raw.Z.path s a k refl) ∙ px }) (Actual.onto y)

    exact : ExactAt boundary page
    exact .ExactAt.zero x = cong (fst Actual.page) (Raw.Z.path s a k refl)
      ∙ ExactAt.zero Actual.exact (kernel-to-nested x)
    exact .ExactAt.preimage x vanishes = PT.map
      (λ { (b , pb) → kernel-from-nested b , Z.path (cong fst pb) })
      (ExactAt.preimage Actual.exact (fst to-nested x) vanishes)

    module QuotientMap = Quotient.Presentation boundary page exact onto

    quotient-equivalence : LeftModuleEquiv Q.H₀-module (Raw.S.E s a k)
    quotient-equivalence = QuotientMap.equivalence

    on-representative : ∀ x → fst (fst quotient-equivalence) (Q.class₀ x) ≡ fst page x
    on-representative x = refl

    j-value : ∀ x → fst page (fst j-cycle x)
      ≡ fst (Raw.S.j s a k) (fst (Raw.j-cover s a k) x)
    j-value x = cong (fst Actual.page) (Raw.Z.path s a k refl) ∙ Actual.j-value x

    k-value : ∀ x → fst (Raw.k-inclusion s a k) (fst (Raw.S.k s a k) (fst page x))
      ≡ fst (Raw.root-k s a k) (fst x)
    k-value x = Actual.k-value (fst to-nested x)

  -- The lift map for d_s is itself an original-transition composite;
  -- this is the concrete root-level formula consumed by long relatives.
  cross-transition : (s a k : ℕ)
    → LeftModuleHom (Raw.Source s (suc (s + a)) k) (Raw.Target s a (suc k))
  cross-transition s a k = compLeftModuleHom
    (LinearIso.forward (path-iso (source-coordinate s (suc (s + a)) k)))
    (cycle-transition s a (suc k))

  cross-value : (s a k : ℕ) (v : fst (Raw.Source s (suc (s + a)) k))
    → fst (Old.cross-transition s a k) v ≡ fst (cross-transition s a k) v
  cross-value s a k v = cong (fst (Raw.k-inclusion s a (suc k)))
      (sym (Coordinate.j-cover-coordinate s (suc (s + a)) k v))
    ∙ Coordinate.cycle-value s a (suc k)
        (Root.Coordinates.move (source-coordinate s (suc (s + a)) k) v)

  differential-on-lift : (s a k : ℕ)
    (x : At.Z.Carrier s a (suc k)) (v : fst (Raw.Source s (suc (s + a)) k))
    → fst (cross-transition s a k) v ≡ fst (Raw.root-k s a (suc k)) (fst x)
    → fst (Raw.N.differential s a k) (fst (At.page s a (suc k)) x)
      ≡ fst (At.page s (suc (s + a)) k) (fst (At.j-cycle s (suc (s + a)) k) v)
  differential-on-lift s a k x v lifting =
    Old.differential-on-lift s a k (fst (At.to-nested s a (suc k)) x) v
      (cross-value s a k v ∙ lifting)
    ∙ cong (fst (Old.At.page s (suc (s + a)) k)) (Raw.Z.path s (suc (s + a)) k refl)
