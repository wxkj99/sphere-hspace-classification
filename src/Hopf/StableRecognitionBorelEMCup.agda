{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelEMCup where

-- Put the concrete coefficient EM cup in the exact degree of the
-- project's implemented integral product.  The natural-number cast
-- is an actual pointed equivalence, and coefficient functoriality is
-- proved across that same cast.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; inducedHom⨂)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM; isHomogeneousEM)
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashPairingPostNaturality as Output
import Hopf.StableRecognitionBorelCoefficientCup as Cup

cast : (C : AbGroup ℓ-zero) {a b : ℕ} → a ≡ b → EM∙ C a →∙ EM∙ C b
fst (cast C p) = subst (EM C) p
snd (cast C p) = Cohomology.subst-EM-0ₖ p

cast-equivalence : (C : AbGroup ℓ-zero) {a b : ℕ} → a ≡ b → EM∙ C a ≃∙ EM∙ C b
fst (cast-equivalence C p) = pathToEquiv (cong (EM C) p)
snd (cast-equivalence C p) = snd (cast C p)

opaque
  cast-natural-value : {C D : AbGroup ℓ-zero} (f : AbGroupHom C D)
    {a b : ℕ} (p : a ≡ b) (x : EM C a)
    → inducedFun-EM f b (subst (EM C) p x)
      ≡ subst (EM D) p (inducedFun-EM f a x)
  cast-natural-value {C} {D} f {a} = J
    (λ b p → (x : EM C a)
      → inducedFun-EM f b (subst (EM C) p x)
        ≡ subst (EM D) p (inducedFun-EM f a x))
    (λ x → cong (inducedFun-EM f a) (transportRefl x)
      ∙ sym (transportRefl (inducedFun-EM f a x)))

module Degrees (n j : ℕ) where
  k l degree : ℕ
  k = suc (suc n)
  l = suc (suc j)
  degree = Mapping.height k j

  target-degree : k +' l ≡ suc (suc degree)
  target-degree = +'≡+ k l ∙ arithmetic ∙ cong (2 +_) (sym (Mapping.height-sum k j))
    where
    arithmetic : k + l ≡ 2 + (k + j)
    arithmetic = solveℕ!

module At (C D E : AbGroup ℓ-zero) (β : AbGroupHom (C ⨂ D) E) (n j : ℕ) where
  open Degrees n j public
  private
    module Native = Cup.At C D E β

  X Y NativeZ Z : Pointed₀
  X = EM∙ C k
  Y = EM∙ D l
  NativeZ = EM∙ E (k +' l)
  Z = EM∙ E (suc (suc degree))

  native : X ⋀∙ Y →∙ NativeZ
  native = Native.smash k l

  target-coordinate : NativeZ ≃∙ Z
  target-coordinate = cast-equivalence E target-degree

  map : X ⋀∙ Y →∙ Z
  map = ≃∙map target-coordinate ∘∙ native

  private
    module P = Pairing.At X Y Z map n j
    module Q = Pairing.At X Y NativeZ native n j
    module N = Output.At.InDegree X Y NativeZ Z native (≃∙map target-coordinate)
      (isHomogeneousEM {G = E} (suc (suc degree))) n j

  product : fst (πGr (suc n) X) → fst (πGr (suc j) Y) → fst (πGr (suc degree) Z)
  product = P.product

  native-product : fst (πGr (suc n) X) → fst (πGr (suc j) Y) → fst (πGr (suc degree) NativeZ)
  native-product = Q.product

  post-product : (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
    → product x y ≡ fst (πHom (suc degree) (≃∙map target-coordinate)) (native-product x y)
  post-product = N.product

module Natural (C D E C' D' E' : AbGroup ℓ-zero)
  (β : AbGroupHom (C ⨂ D) E) (β' : AbGroupHom (C' ⨂ D') E')
  (left : AbGroupHom C C') (right : AbGroupHom D D') (target : AbGroupHom E E')
  (square : compGroupHom (inducedHom⨂ left right) β' ≡ compGroupHom β target)
  (n j : ℕ) where
  private
    module S = At C D E β n j
    module T = At C' D' E' β' n j
    module N = Cup.Natural C D E C' D' E' β β' left right target square

  opaque
    pointed : Cup.em-map target (suc (suc S.degree)) ∘∙ S.map
      ≡ T.map ∘∙ (Cup.em-map left S.k ⋀→∙ Cup.em-map right S.l)
    pointed = ⋀→∙Homogeneous≡ (isHomogeneousEM {G = E'} (suc (suc S.degree)))
      (λ x y → cast-natural-value target S.target-degree
          (Cup.At.cup C D E β S.k S.l x y)
        ∙ cong (subst (EM E') S.target-degree) (N.value S.k S.l x y))
