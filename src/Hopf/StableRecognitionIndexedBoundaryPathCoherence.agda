{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedBoundaryPathCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedRootCycleCoordinates as RootAPI
import Hopf.StableRecognitionIndexedRootInitialCoordinates as InitialAPI
import Hopf.StableRecognitionLinearCoordinateComposition as Composition
import Hopf.StableRecognitionSetLinearCoordinates as SetCoordinates

degree-successor : (s k : ℕ)
  → homotopy-index s (suc k) ≡ suc (homotopy-index s k)
degree-successor zero k = refl
degree-successor (suc s) k = degree-successor s (suc k)

module Paths {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  private
    module Root = RootAPI.Coordinates C
    module Initial = InitialAPI.Coordinates C

  -- This is an equality of the ACTUAL two recursive module paths.
  -- The module universe is not assumed to be a set.
  source-composite : (s a k : ℕ)
    → sym (Root.source-coordinate s a k) ∙ Initial.source s a k
      ≡ cong (Root.Raw.O.D (source-stage s a)) (degree-successor s k)
  source-composite zero a k = sym (rUnit refl)
  source-composite (suc s) a k = source-composite s (suc (s + a)) (suc k)

module Move {ℓ : Level} {R : Ring ℓ} where
  private module M = Composition.Over {R = R}

  backward-sym : {A B : LeftModule R ℓ} (p : A ≡ B) (x : fst B)
    → fst (LinearIso.backward (path-iso p)) x ≡ M.move (sym p) x
  backward-sym {A} p = J
    (λ B p → (x : fst B)
      → fst (LinearIso.backward (path-iso p)) x ≡ M.move (sym p) x)
    (λ x → cong (λ e → fst (LinearIso.backward e) x) (path-iso-refl A)
      ∙ sym (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl A))) p

module At {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero)
  (s a k : ℕ) where
  private
    module Root = RootAPI.Coordinates C
    module Initial = InitialAPI.Coordinates C
    module O = Root.Raw.O
    module M = Composition.Over {R = R}
    module MS = Move {R = R}
    c = suc (s + a)

  low high h h' : ℕ
  low = source-stage s c
  high = suc (s + source-stage s a)
  h = homotopy-index s (suc k)
  h' = homotopy-index s k

  stage : low ≡ high
  stage = InitialAPI.cycle-source-stage s a

  degree : h ≡ suc h'
  degree = degree-successor s k

  Source Target : LeftModule R ℓ
  Source = O.D high h
  Target = O.D low (suc h')

  private
    p : O.D low h ≡ Source
    p = cong (λ v → O.D v h) stage
    q : Root.Raw.Source s c k ≡ O.D low h
    q = Root.source-coordinate s c k
    r : Root.Raw.Source s c k ≡ Target
    r = Initial.source s c k

  raw : LinearIso Source Target
  raw = compose (inverse (path-iso p))
    (compose (inverse (path-iso q)) (path-iso r))

  Index : Type
  Index = ℕ × ℕ

  term : Index → LeftModule R ℓ
  term v = O.D (fst v) (snd v)

  module Coordinate = SetCoordinates.On (isSet× isSetℕ isSetℕ) term

  stage-back : Path Index (high , h) (low , h)
  stage-back i = stage (~ i) , h

  degree-low : Path Index (low , h) (low , suc h')
  degree-low i = low , degree i

  stage-next : Path Index (low , suc h') (high , suc h')
  stage-next i = stage i , suc h'

  degree-high : Path Index (high , h) (high , suc h')
  degree-high i = high , degree i

  normal : fst Source → fst Target
  normal x = Coordinate.forward degree-low (Coordinate.forward stage-back x)

  value : (x : fst Source) → fst (LinearIso.forward raw) x ≡ normal x
  value x = cong (M.move r)
      (MS.backward-sym q (fst (LinearIso.backward (path-iso p)) x))
    ∙ M.composite (sym q) r (fst (LinearIso.backward (path-iso p)) x)
    ∙ cong (λ path → M.move path (fst (LinearIso.backward (path-iso p)) x))
      (Paths.source-composite C s c k)
    ∙ cong (M.move (cong (O.D low) degree)) (MS.backward-sym p x)

  after-stage : (x : fst Source)
    → Coordinate.forward stage-next (fst (LinearIso.forward raw) x)
      ≡ Coordinate.forward degree-high x
  after-stage x = cong (Coordinate.forward stage-next) (value x)
    ∙ cong (Coordinate.forward stage-next)
      (Coordinate.composite stage-back degree-low (stage-back ∙ degree-low) x)
    ∙ Coordinate.composite (stage-back ∙ degree-low) stage-next degree-high x
