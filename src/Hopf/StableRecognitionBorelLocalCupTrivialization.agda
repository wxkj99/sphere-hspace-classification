{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalCupTrivialization where

-- The actual local-system trivialization preserves the specified
-- fiber cup, its tensor homomorphism, and its full EM smash map.
-- The cochain equation below uses precisely the pointwise EM
-- transports occurring in FirstPageOrdinary, not new coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; ⊗elimProp; inducedHom⨂)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionLocalTrivializationNaturality as Natural
import Hopf.StableRecognitionBorelCoefficientCup as Cup

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (q r : ℕ) where
  private
    module Fiber (b : typ B) = Cup.Coefficients (F b) q r
    C D E : typ B → AbGroup ℓ-zero
    C = Fiber.C
    D = Fiber.D
    E = Fiber.E
    module C₀ = Natural.Normalize B connected C
    module D₀ = Natural.Normalize B connected D
    module E₀ = Natural.Normalize B connected E
    module Binary = Natural.Binary B connected C D E Fiber.cup
    module Target = AbGroupStr (snd (E (pt B)))

  left : (b : typ B) → AbGroupHom (C b) (C (pt B))
  left b = Natural.transport-hom (C₀.T.coefficient-path b)

  right : (b : typ B) → AbGroupHom (D b) (D (pt B))
  right b = Natural.transport-hom (D₀.T.coefficient-path b)

  target : (b : typ B) → AbGroupHom (E b) (E (pt B))
  target b = Natural.transport-hom (E₀.T.coefficient-path b)

  coefficient-square : (b : typ B) (x : fst (C b)) (y : fst (D b))
    → fst (target b) (Fiber.cup b x y)
      ≡ Fiber.cup (pt B) (fst (left b) x) (fst (right b) y)
  coefficient-square = Binary.normalization

  private
    lhs rhs : (b : typ B) → AbGroupHom (C b ⨂ D b) (E (pt B))
    lhs b = compGroupHom (inducedHom⨂ (left b) (right b)) (Fiber.tensor-hom (pt B))
    rhs b = compGroupHom (Fiber.tensor-hom b) (target b)

  opaque
    tensor-square : (b : typ B) → lhs b ≡ rhs b
    tensor-square b = GroupHom≡ (funExt
      (⊗elimProp (λ _ → Target.is-set _ _)
        (λ x y → sym (coefficient-square b x y))
        (λ x y p s → IsGroupHom.pres· (snd (lhs b)) x y
          ∙ cong₂ Target._+_ p s ∙ sym (IsGroupHom.pres· (snd (rhs b)) x y))))

  private
    module N (b : typ B) = Cup.Natural (C b) (D b) (E b)
      (C (pt B)) (D (pt B)) (E (pt B))
      (Fiber.tensor-hom b) (Fiber.tensor-hom (pt B))
      (left b) (right b) (target b) (tensor-square b)

  smash-square : (b : typ B) (p s : ℕ)
    → Cup.em-map (target b) (p +' s) ∘∙ Fiber.Operation.smash b p s
      ≡ Fiber.Operation.smash (pt B) p s ∘∙
        (Cup.em-map (left b) p ⋀→∙ Cup.em-map (right b) s)
  smash-square b = N.pointed b

  opaque
    transport-value : (b : typ B) (p s : ℕ) (x : EM (C b) p) (y : EM (D b) s)
      → subst (λ G → EM G (p +' s)) (E₀.T.coefficient-path b)
          (Fiber.Operation.cup b p s x y)
        ≡ Fiber.Operation.cup (pt B) p s
          (subst (λ G → EM G p) (C₀.T.coefficient-path b) x)
          (subst (λ G → EM G s) (D₀.T.coefficient-path b) y)
    transport-value b p s x y =
        sym (Natural.transport-EM (E₀.T.coefficient-path b) (p +' s)
          (Fiber.Operation.cup b p s x y))
      ∙ N.value b p s x y
      ∙ cong₂ (Fiber.Operation.cup (pt B) p s)
          (Natural.transport-EM (C₀.T.coefficient-path b) p x)
          (Natural.transport-EM (D₀.T.coefficient-path b) s y)

  private
    module TC = Trivialization.Trivialize B connected C
    module TD = Trivialization.Trivialize B connected D
    module TE = Trivialization.Trivialize B connected E

  cochains-square : (p s : ℕ)
    (x : (b : typ B) → EM (C b) p) (y : (b : typ B) → EM (D b) s)
    → fst (TE.ChangeFamily.cochains (p +' s))
        (λ b → Fiber.Operation.cup b p s (x b) (y b))
      ≡ (λ b → Fiber.Operation.cup (pt B) p s
          (fst (TC.ChangeFamily.cochains p) x b)
          (fst (TD.ChangeFamily.cochains s) y b))
  cochains-square p s x y = funExt λ b → transport-value b p s (x b) (y b)
