{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionLocalTrivializationNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport using (subst⁻Subst)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.Group.MorphismProperties
  using (makeIsGroupHom; GroupHom≡; idGroupHom; compGroupHom)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM-id; inducedFun-EM-comp)
import Cubical.HITs.Truncation as Tr
import Hopf.StableRecognitionLocalTrivialization as Trivialization

-- A proposition-valued family over a connected pointed base is fixed
-- by its value at the basepoint.  This consumes actual truncated paths.
extend-proposition : (B : Pointed₀) → isConnected 3 (typ B)
  → (P : typ B → Type) → ((b : typ B) → isProp (P b))
  → P (pt B) → (b : typ B) → P b
extend-proposition B connected P prop at-point b =
  Tr.rec (isProp→isSet (prop b)) (λ p → subst P p at-point)
    (fst (isConnectedPath 2 connected (pt B) b))

transport-hom : {C D : AbGroup ℓ-zero} → C ≡ D → AbGroupHom C D
fst (transport-hom p) = subst fst p
snd (transport-hom p) = makeIsGroupHom (Trivialization.transport-add p 0)

transport-hom-refl : (C : AbGroup ℓ-zero)
  → transport-hom (refl {x = C}) ≡ idGroupHom
transport-hom-refl C = GroupHom≡ (funExt (substRefl {B = λ (G : AbGroup ℓ-zero) → fst G} {x = C}))

-- The coefficient functor of the specified transport homomorphism is
-- the actual EM transport.  This is proved by path induction, not by
-- choosing another EM equivalence with the same group types.
transport-EM : {C D : AbGroup ℓ-zero} (p : C ≡ D) (q : ℕ) (x : EM C q)
  → inducedFun-EM {G' = C} {H' = D} (transport-hom p) q x ≡ subst (λ G → EM G q) p x
transport-EM {C} = J
  (λ D p → (q : ℕ) (x : EM C q) →
    inducedFun-EM {G' = C} {H' = D} (transport-hom p) q x ≡ subst (λ G → EM G q) p x)
  (λ q x → cong (λ f → inducedFun-EM {G' = C} {H' = C} f q x) (transport-hom-refl C)
    ∙ inducedFun-EM-id {G' = C} q x ∙ sym (substRefl {B = λ G → EM G q} {x = C} x))

module Normalize (B : Pointed₀) (connected : isConnected 3 (typ B))
  (C : typ B → AbGroup ℓ-zero) where
  module T = Trivialization.Family B connected C

  value : (b : typ B) → fst (C b) → fst (C (pt B))
  value b = subst fst (T.coefficient-path b)

  at-point : (x : fst (C (pt B))) → value (pt B) x ≡ x
  at-point x = cong (λ p → subst fst p x) T.coefficient-path-point
    ∙ substRefl {B = λ (G : AbGroup ℓ-zero) → fst G} {x = C (pt B)} x

  path-to-base : (b : typ B) (p : b ≡ pt B)
    → T.coefficient-path b ≡ cong C p
  path-to-base b p = cong (cong T.through-truncation)
    (isProp→isSet (isContr→isProp connected) _ _
      (isContr→isProp connected Tr.∣ b ∣ₕ Tr.∣ pt B ∣ₕ)
      (cong Tr.∣_∣ₕ p))

module Binary (B : Pointed₀) (connected : isConnected 3 (typ B))
  (C D E : typ B → AbGroup ℓ-zero)
  (μ : (b : typ B) → fst (C b) → fst (D b) → fst (E b)) where
  module C₀ = Normalize B connected C
  module D₀ = Normalize B connected D
  module E₀ = Normalize B connected E

  normalization : (b : typ B) (x : fst (C b)) (y : fst (D b))
    → E₀.value b (μ b x y)
      ≡ μ (pt B) (C₀.value b x) (D₀.value b y)
  normalization = extend-proposition B connected
    (λ b → (x : fst (C b)) (y : fst (D b)) →
      E₀.value b (μ b x y) ≡ μ (pt B) (C₀.value b x) (D₀.value b y))
    (λ b → isPropΠ2 λ _ _ → AbGroupStr.is-set (snd (E (pt B))) _ _)
    (λ x y → E₀.at-point (μ (pt B) x y)
      ∙ cong₂ (μ (pt B)) (sym (C₀.at-point x)) (sym (D₀.at-point y)))

module Units (B : Pointed₀) (connected : isConnected 3 (typ B))
  (C : typ B → AbGroup ℓ-zero) (unit : (b : typ B) → fst (C b)) where
  module N = Normalize B connected C

  normalization : (b : typ B) → N.value b (unit b) ≡ unit (pt B)
  normalization = extend-proposition B connected
    (λ b → N.value b (unit b) ≡ unit (pt B))
    (λ _ → AbGroupStr.is-set (snd (C (pt B))) _ _)
    (N.at-point (unit (pt B)))

module BasedMap (B B' : Pointed₀)
  (connected : isConnected 3 (typ B)) (connected' : isConnected 3 (typ B'))
  (C : typ B → AbGroup ℓ-zero) (D : typ B' → AbGroup ℓ-zero)
  (base : B' →∙ B)
  (φ : (b : typ B') → AbGroupHom (C (fst base b)) (D b)) where
  module S = Normalize B connected C
  module T = Normalize B' connected' D

  base-path : C (fst base (pt B')) ≡ C (pt B)
  base-path = cong C (snd base)

  -- The specified basepoint transport is part of this coefficient map.
  coefficient-hom : AbGroupHom (C (pt B)) (D (pt B'))
  coefficient-hom = compGroupHom (transport-hom (sym base-path)) (φ (pt B'))

  back-at-point : (x : fst (C (fst base (pt B'))))
    → subst fst (sym base-path) (S.value (fst base (pt B')) x) ≡ x
  back-at-point x = cong (subst fst (sym base-path))
    (cong (λ p → subst fst p x) (S.path-to-base _ (snd base)))
    ∙ subst⁻Subst fst base-path x

  normalization : (b : typ B') (x : fst (C (fst base b)))
    → T.value b (fst (φ b) x) ≡ fst coefficient-hom (S.value (fst base b) x)
  normalization = extend-proposition B' connected'
    (λ b → (x : fst (C (fst base b))) →
      T.value b (fst (φ b) x) ≡ fst coefficient-hom (S.value (fst base b) x))
    (λ _ → isPropΠ λ _ → AbGroupStr.is-set (snd (D (pt B'))) _ _)
    (λ x → T.at-point (fst (φ (pt B')) x)
      ∙ sym (cong (fst (φ (pt B'))) (back-at-point x)))

  hom-square : (b : typ B')
    → compGroupHom (φ b) (transport-hom (T.T.coefficient-path b))
      ≡ compGroupHom (transport-hom (S.T.coefficient-path (fst base b))) coefficient-hom
  hom-square b = GroupHom≡ (funExt (normalization b))

  EM-square : (b : typ B') (p : ℕ) (x : EM (C (fst base b)) p)
    → subst (λ G → EM G p) (T.T.coefficient-path b) (inducedFun-EM {G' = C (fst base b)} {H' = D b} (φ b) p x)
      ≡ inducedFun-EM {G' = C (pt B)} {H' = D (pt B')} coefficient-hom p
        (subst (λ G → EM G p) (S.T.coefficient-path (fst base b)) x)
  EM-square b p x =
      sym (transport-EM (T.T.coefficient-path b) p (inducedFun-EM {G' = C (fst base b)} {H' = D b} (φ b) p x))
    ∙ sym (inducedFun-EM-comp {G' = C (fst base b)} {H' = D b} {L' = D (pt B')} (φ b) (transport-hom (T.T.coefficient-path b)) p x)
    ∙ cong (λ f → inducedFun-EM {G' = C (fst base b)} {H' = D (pt B')} f p x) (hom-square b)
    ∙ inducedFun-EM-comp {G' = C (fst base b)} {H' = C (pt B)} {L' = D (pt B')} (transport-hom (S.T.coefficient-path (fst base b))) coefficient-hom p x
    ∙ cong (inducedFun-EM {G' = C (pt B)} {H' = D (pt B')} coefficient-hom p)
        (transport-EM (S.T.coefficient-path (fst base b)) p x)
