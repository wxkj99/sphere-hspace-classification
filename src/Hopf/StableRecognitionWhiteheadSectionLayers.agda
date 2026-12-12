{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadSectionLayers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; GroupEquiv→GroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω≃∙; Ω^≃∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πIso)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; ΩEM+1→EM-refl)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionLocalCohomology as Local

-- Taking sections of an already specified pointed family equivalence.
sections-equivalence : (B : Type) (X Y : B → Pointed₀)
  → ((b : B) → X b ≃∙ Y b) → Πᵘ∙ B X ≃∙ Πᵘ∙ B Y
sections-equivalence B X Y e = isoToEquiv comparison ,
  (λ i b → snd (e b) i)
  where
  comparison : Iso ((b : B) → typ (X b)) ((b : B) → typ (Y b))
  Iso.fun comparison s b = fst (fst (e b)) (s b)
  Iso.inv comparison s b = invEq (fst (e b)) (s b)
  Iso.sec comparison s i b = secEq (fst (e b)) (s b) i
  Iso.ret comparison s i b = retEq (fst (e b)) (s b) i

-- Function extensionality is the actual loop/section comparison.  Its
-- inverse laws and basepoint are judgmental; no connectivity of sections
-- is inferred from the connectivity of their fibers.
section-loop : (B : Type) (X : B → Pointed₀)
  → Ω (Πᵘ∙ B X) ≃∙ Πᵘ∙ B (λ b → Ω (X b))
section-loop B X = isoToEquiv comparison , refl
  where
  comparison : Iso (typ (Ω (Πᵘ∙ B X))) ((b : B) → typ (Ω (X b)))
  Iso.fun comparison p b i = p i b
  Iso.inv comparison s i b = s b i
  Iso.sec comparison s = refl
  Iso.ret comparison p = refl

section-loops : (k : ℕ) (B : Type) (X : B → Pointed₀)
  → (Ω^ k) (Πᵘ∙ B X) ≃∙ Πᵘ∙ B (λ b → (Ω^ k) (X b))
section-loops zero B X = idEquiv _ , refl
section-loops (suc k) B X = compEquiv∙ (Ω≃∙ (section-loops k B X))
  (section-loop B (λ b → (Ω^ k) (X b)))

-- The same finite EM decoder works for a varying coefficient group.
em-step : (C : AbGroup ℓ-zero) (p : ℕ) → Ω (EM∙ C (suc p)) ≃∙ EM∙ C p
em-step C p = isoToEquiv (invIso (Iso-EM-ΩEM+1 {G = C} p)) , ΩEM+1→EM-refl p

em-loops : (C : AbGroup ℓ-zero) (k p : ℕ)
  → (Ω^ k) (EM∙ C (Mapping.height k p)) ≃∙ EM∙ C p
em-loops C zero p = idEquiv _ , refl
em-loops C (suc k) p = compEquiv∙ (Ω≃∙ (em-loops C k (suc p))) (em-step C p)

em-loops-sum : (C : AbGroup ℓ-zero) (k p : ℕ)
  → (Ω^ k) (EM∙ C (k + p)) ≃∙ EM∙ C p
em-loops-sum C k p = subst
  (λ m → (Ω^ k) (EM∙ C m) ≃∙ EM∙ C p)
  (Mapping.height-sum k p) (em-loops C k p)

module Family (B : Type) (F : B → Type) (n q : ℕ) where
  a : ℕ
  a = suc (suc (suc n))

  M : ℕ
  M = Mapping.height a q

  module L = Layers.Sections B F M a

  Coefficient : B → AbGroup ℓ-zero
  Coefficient b = E.coHomGr q ℤ/2 (F b)

  ActualLayer : Pointed₀
  ActualLayer = L.Layer , L.layer-point

  EMSections : Pointed₀
  EMSections = Πᵘ∙ B (λ b → EM∙ (Coefficient b) (suc (suc n)))

  pointwise : ActualLayer ≃∙ Πᵘ∙ B (λ b →
    Layers.At.Layer (Tower.Sections.mapping B F M b) a ,
    Layers.At.layer-point (Tower.Sections.mapping B F M b) a)
  pointwise = isoToEquiv L.pointwiseIso , refl

  layer-to-sections : ActualLayer ≃∙ EMSections
  layer-to-sections = compEquiv∙ pointwise
    (sections-equivalence B _ _ (λ b → Normalization.MappingLayer.layer-to-EM (F b) n q))

  -- This is the genuine dependent family comparison along any base path.
  -- It supplies transport/monodromy compatibility, not a claim about an
  -- arbitrary noninvertible map between two fibers.
  family-path : {b c : B} (p : b ≡ c)
    → PathP (λ i →
        (Layers.At.Layer (Tower.Sections.mapping B F M (p i)) a ,
         Layers.At.layer-point (Tower.Sections.mapping B F M (p i)) a)
        ≃∙ EM∙ (Coefficient (p i)) (suc (suc n)))
      (Normalization.MappingLayer.layer-to-EM (F b) n q)
      (Normalization.MappingLayer.layer-to-EM (F c) n q)
  family-path p i = Normalization.MappingLayer.layer-to-EM (F (p i)) n q

-- An actual first-page object in the stable range.  Here k = j+2 loops
-- the layer, and a = k+p+1.  Thus its relative homotopy index is k+1;
-- after M = a+q this is exactly p = M-q-(k+1).
module FirstPage (B : Type) (F : B → Type) (j p q : ℕ) where
  k : ℕ
  k = suc (suc j)

  module L = Family B F (j + p) q
  module H = Local.At B L.Coefficient

  LocalCohomology : Type
  LocalCohomology = H.H p

  LocalCohomologyGroup : AbGroup ℓ-zero
  LocalCohomologyGroup = H.group p

  loops-to-cochains : (Ω^ k) L.ActualLayer ≃∙
    Πᵘ∙ B (λ b → EM∙ (L.Coefficient b) p)
  loops-to-cochains = compEquiv∙
    (Ω^≃∙ k L.layer-to-sections)
    (compEquiv∙ (section-loops k B (λ b → EM∙ (L.Coefficient b) (k + p)))
      (sections-equivalence B _ _ (λ b → em-loops-sum (L.Coefficient b) k p)))

  -- This comparison uses the fixed normalized layer equivalence and the
  -- actual dependent EM decoder.  Both factors preserve the group law.
  actual-first-page-group : GroupIso (πGr (suc j) L.ActualLayer)
    (AbGroup→Group LocalCohomologyGroup)
  actual-first-page-group = compGroupIso
    (GroupEquiv→GroupIso (πIso L.layer-to-sections (suc j)))
    (H.coefficientGroupIso-sum (suc j) p)

  actual-first-page : Iso (π k L.ActualLayer) LocalCohomology
  actual-first-page = fst actual-first-page-group
