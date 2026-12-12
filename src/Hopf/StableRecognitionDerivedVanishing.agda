{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionDerivedVanishing where

-- Contractibility descends through actual images and actual homology,
-- with no choice of a representative. These lemmas are deliberately
-- about the existing kernel/image quotient, not an axiomatic page.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionExactCoupleImage
open import Hopf.StableRecognitionIndexedCouple
open import Hopf.StableRecognitionDerivedIndices

module ImageVanishing {ℓ : Level} {R : Ring ℓ} {A B : LeftModule R ℓ}
  (f : LeftModuleHom A B) where
  module I = Image f
  private
    module A = LeftModuleStr (snd A)
    module B = LeftModuleStr (snd B)

  from-target : isContr (fst B) → isContr I.Image
  from-target small = I.image-zero , λ x → I.path (isContr→isProp small B.0m (fst x))

  from-source : isContr (fst A) → isContr I.Image
  from-source small = I.image-zero , I.elimProp (λ _ → I.is-set _ _)
    (λ x → I.path (sym (IsLeftModuleHom.pres0 (snd f))
      ∙ cong (fst f) (isContr→isProp small A.0m x)))

homology-from-center : ∀ {ℓ} {R : Ring ℓ} (W : Window {R = R})
  → isContr (fst (Window.center W)) → isContr (Homology.H W)
homology-from-center W small = H.cycle-class H.Cycles.cycle-zero ,
  SQ.elimProp (λ _ → SQ.squash/ _ _) (λ x →
    cong H.cycle-class (H.Cycles.cycle-path (isContr→isProp small _ (fst x))))
  where
  module H = Homology W

exact-center : ∀ {ℓ} {R : Ring ℓ} {A B C : LeftModule R ℓ}
  (f : LeftModuleHom A B) (g : LeftModuleHom B C) → ExactAt f g
  → isContr (fst A) → isContr (fst C) → isContr (fst B)
exact-center {A = A} {B} {C} f g exact left right = B.0m , λ x →
  PT.rec (B.is-set _ _) (λ { (a , p) → sym (IsLeftModuleHom.pres0 (snd f))
    ∙ cong (fst f) (isContr→isProp left A.0m a) ∙ p })
    (ExactAt.preimage exact x (isContr→isProp right _ _))
  where
  module A = LeftModuleStr (snd A)
  module B = LeftModuleStr (snd B)

module Pages {ℓ : Level} {R : Ring ℓ} (C : IndexedCouple R zero) where
  module P (s : ℕ) = IndexedCouple (iterate s C)

  D-from-target : (s a k : ℕ)
    → isContr (fst (P.D zero (target-stage s a) (homotopy-index s k)))
    → isContr (fst (P.D s a k))
  D-from-target zero a k small = small
  D-from-target (suc s) a k small =
    ImageVanishing.from-target (P.i s (s + a) (suc k))
      (D-from-target s (s + a) (suc k) small)

  D-from-source : (s a k : ℕ)
    → isContr (fst (P.D zero (source-stage s a) (homotopy-index s k)))
    → isContr (fst (P.D s a k))
  D-from-source zero a k small = small
  D-from-source (suc s) a k small =
    ImageVanishing.from-source (P.i s (s + a) (suc k))
      (D-from-source s (suc (s + a)) (suc k) small)

  E-from-center : (s a k : ℕ)
    → isContr (fst (P.E zero (source-stage s a) (homotopy-index s k)))
    → isContr (fst (P.E s a k))
  E-from-center zero a k small = small
  E-from-center (suc s) a k small =
    homology-from-center (At.window (iterate s C) a k)
      (E-from-center s (suc (s + a)) (suc k) small)

  stable-criterion : (s a k : ℕ)
    → isContr (fst (P.D zero (target-stage s a) (homotopy-index s (suc k))))
    → isContr (fst (P.D zero (source-stage s (suc (s + a))) (homotopy-index s k)))
    → isContr (fst (P.E s a k))
  stable-criterion s a k low high = exact-center (P.j s a k) (P.k s a k)
    (P.j-k s a k) (D-from-target s a (suc k) low)
    (D-from-source s (suc (s + a)) k high)
