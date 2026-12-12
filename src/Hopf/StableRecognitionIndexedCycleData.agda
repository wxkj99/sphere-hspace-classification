{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedCycleData where

-- Root representatives for the actual indexed engine. Sources and
-- targets follow the literal recursive window, so no negative index
-- or silently truncated subtraction enters the construction.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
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
open import Hopf.StableRecognitionFiniteComparison using (Injective)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionImagePullback as Pullback

module Data {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module O = Indexed.IndexedCouple C
  module S (s : ℕ) = Indexed.IndexedCouple (Indexed.iterate s C)
  module N (s : ℕ) = Indexed.At (Indexed.iterate s C)

  Source Middle Target : (s a k : ℕ) → LeftModule R ℓ
  Source zero a k = O.D a (suc k)
  Source (suc s) a k = Source s (suc (s + a)) (suc k)
  Middle zero a k = O.E a k
  Middle (suc s) a k = Middle s (suc (s + a)) (suc k)
  Target zero a k = O.D (suc a) k
  Target (suc s) a k = Target s (suc (s + a)) (suc k)

  root-j : (s a k : ℕ) → LeftModuleHom (Source s a k) (Middle s a k)
  root-j zero a k = O.j a k
  root-j (suc s) a k = root-j s (suc (s + a)) (suc k)

  root-k : (s a k : ℕ) → LeftModuleHom (Middle s a k) (Target s a k)
  root-k zero a k = O.k a k
  root-k (suc s) a k = root-k s (suc (s + a)) (suc k)

  root-j-k : (s a k : ℕ) (x : fst (Source s a k))
    → fst (root-k s a k) (fst (root-j s a k) x) ≡ LeftModuleStr.0m (snd (Target s a k))
  root-j-k zero a k = ExactAt.zero (O.j-k a k)
  root-j-k (suc s) a k = root-j-k s (suc (s + a)) (suc k)

  j-cover : (s a k : ℕ) → LeftModuleHom (Source s a k) (S.D s a (suc k))
  j-cover zero a k = idLeftModuleHom (O.D a (suc k))
  j-cover (suc s) a k = compLeftModuleHom (j-cover s (suc (s + a)) (suc k))
    (N.Im.factor s (s + a) (suc (suc k)))

  j-cover-onto : (s a k : ℕ) → isSurjection (fst (j-cover s a k))
  j-cover-onto zero a k x = PT.∣ x , refl ∣₁
  j-cover-onto (suc s) a k x = PT.rec PT.isPropPropTrunc
    (λ { (y , py) → PT.map
      (λ { (z , pz) → z , cong (fst (N.Im.factor s (s + a) (suc (suc k)))) pz ∙ py })
      (j-cover-onto s (suc (s + a)) (suc k) y) })
    (N.Im.onto s (s + a) (suc (suc k)) x)

  k-inclusion : (s a k : ℕ)
    → LeftModuleHom (S.D s (suc (s + a)) k) (Target s a k)
  k-inclusion zero a k = idLeftModuleHom (O.D (suc a) k)
  k-inclusion (suc s) a k = compLeftModuleHom
    (LinearIso.forward (N.step-coordinate s (suc (s + a)) k))
    (compLeftModuleHom (N.Next.IN.inclusion s a k)
      (k-inclusion s (suc (s + a)) (suc k)))

  k-inclusion-injective : (s a k : ℕ) → Injective (fst (k-inclusion s a k))
  k-inclusion-injective zero a k x y p = p
  k-inclusion-injective (suc s) a k x y p =
    sym (LinearIso.retract coordinate x)
    ∙ cong (fst (LinearIso.backward coordinate))
        (N.Next.IN.path s a k (k-inclusion-injective s (suc (s + a)) (suc k) _ _ p))
    ∙ LinearIso.retract coordinate y
    where
    coordinate = N.step-coordinate s (suc (s + a)) k

  module Z (s a k : ℕ) = Pullback.Pullback (k-inclusion s a k) (root-k s a k)

  kernel-complex : (s a k : ℕ) → TwoTerm R
  kernel-complex s a k .TwoTerm.C₁ = Source s a k
  kernel-complex s a k .TwoTerm.C₀ = S.D s a (suc k)
  kernel-complex s a k .TwoTerm.differential = j-cover s a k

  module K (s a k : ℕ) = NativeHomology (kernel-complex s a k)

  j-cycle : (s a k : ℕ) → LeftModuleHom (Source s a k) (Z.module-of s a k)
  j-cycle s a k = Z.restrict s a k (root-j s a k)
    (λ x → PT.∣ LeftModuleStr.0m (snd (S.D s (suc (s + a)) k)) ,
      IsLeftModuleHom.pres0 (snd (k-inclusion s a k)) ∙ sym (root-j-k s a k x) ∣₁)

  boundary : (s a k : ℕ) → LeftModuleHom (K.H₁-module s a k) (Z.module-of s a k)
  boundary s a k = compLeftModuleHom (K.cycle-inclusion s a k) (j-cycle s a k)

  boundary-complex : (s a k : ℕ) → TwoTerm R
  boundary-complex s a k .TwoTerm.C₁ = K.H₁-module s a k
  boundary-complex s a k .TwoTerm.C₀ = Z.module-of s a k
  boundary-complex s a k .TwoTerm.differential = boundary s a k

  module Q (s a k : ℕ) = NativeHomology (boundary-complex s a k)

  forget : (s a k : ℕ) → LeftModuleHom (Z.module-of (suc s) a k)
    (Z.module-of s (suc (s + a)) (suc k))
  forget s a k = Z.restrict s (suc (s + a)) (suc k) (Z.inclusion (suc s) a k)
    (λ x → PT.map (λ { (y , p) →
      fst (fst (LinearIso.forward (N.step-coordinate s (suc (s + a)) k)) y) , p }) (snd x))
