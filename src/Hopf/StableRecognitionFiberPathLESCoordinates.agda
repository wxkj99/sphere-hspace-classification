{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberPathLESCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashNullSquareSplit as Path
import Hopf.StableRecognitionLESBoundaryNaturality as Basic
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionFiberNaturality as Compose

-- Naturality of the actual LES under the project's actual J-defined
-- pointed path equivalence.  Both directions keep its JRefl point
-- calibration.  These are the coordinates used by the original long
-- fibers, rather than a newly chosen equivalence of the same types.
forward : {A B : Pointed₀} → A ≡ B → A →∙ B
forward p = ≃∙map (Square.pointed-path-equivalence p)

forward-refl : (A : Pointed₀) → forward (refl {x = A}) ≡ idfun∙ A
forward-refl A = cong ≃∙map
  (JRefl (λ B _ → A ≃∙ B) (idEquiv (typ A) , refl))

inclusion : {A B : Pointed₀} (f : A →∙ B) → fiber∙ f →∙ A
inclusion f = fst , refl

include-forward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  → inclusion g ∘∙ forward (cong fiber∙ p) ≡ inclusion f
include-forward f g p = J
  (λ g p → inclusion g ∘∙ forward (cong fiber∙ p) ≡ inclusion f)
  (cong (inclusion f ∘∙_) (forward-refl (fiber∙ f))
   ∙ ∘∙-idˡ (inclusion f)) p

include-backward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  → inclusion f ∘∙ Path.inverse-map (cong fiber∙ p) ≡ inclusion g
include-backward f g p = J
  (λ g p → inclusion f ∘∙ Path.inverse-map (cong fiber∙ p) ≡ inclusion g)
  (cong (inclusion f ∘∙_) (Path.inverse-refl (fiber∙ f))
   ∙ ∘∙-idˡ (inclusion f)) p

basic-forward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  → forward (cong fiber∙ p) ∘∙ Basic.basic f ≡ Basic.basic g
basic-forward f g p = J
  (λ g p → forward (cong fiber∙ p) ∘∙ Basic.basic f ≡ Basic.basic g)
  (cong (_∘∙ Basic.basic f) (forward-refl (fiber∙ f))
   ∙ ∘∙-idʳ (Basic.basic f)) p

boundary-forward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  (n : ℕ) (x : fst (πGr (suc n) B))
  → fst (πHom n (forward (cong fiber∙ p))) (fst (LES.πLES.B→fib f n) x)
    ≡ fst (LES.πLES.B→fib g n) x
boundary-forward {B = B} f g p = J
  (λ g p → (n : ℕ) (x : fst (πGr (suc n) B))
    → fst (πHom n (forward (cong fiber∙ p))) (fst (LES.πLES.B→fib f n) x)
      ≡ fst (LES.πLES.B→fib g n) x)
  (λ n x → cong (λ h → fst (πHom n h) (fst (LES.πLES.B→fib f n) x))
      (forward-refl (fiber∙ f))
    ∙ Identity.π-identity n (fiber∙ f) (fst (LES.πLES.B→fib f n) x)) p

boundary-backward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  (n : ℕ) (x : fst (πGr (suc n) B))
  → fst (πHom n (Path.inverse-map (cong fiber∙ p))) (fst (LES.πLES.B→fib g n) x)
    ≡ fst (LES.πLES.B→fib f n) x
boundary-backward {B = B} f g p = J
  (λ g p → (n : ℕ) (x : fst (πGr (suc n) B))
    → fst (πHom n (Path.inverse-map (cong fiber∙ p))) (fst (LES.πLES.B→fib g n) x)
      ≡ fst (LES.πLES.B→fib f n) x)
  (λ n x → cong (λ h → fst (πHom n h) (fst (LES.πLES.B→fib f n) x))
      (Path.inverse-refl (fiber∙ f))
    ∙ Identity.π-identity n (fiber∙ f) (fst (LES.πLES.B→fib f n) x)) p

inclusion-forward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  (n : ℕ) (x : fst (πGr n (fiber∙ f)))
  → fst (πHom n (inclusion g)) (fst (πHom n (forward (cong fiber∙ p))) x)
    ≡ fst (πHom n (inclusion f)) x
inclusion-forward f g p n x =
  sym (Compose.π-compose n (inclusion g) (forward (cong fiber∙ p)) x)
  ∙ cong (λ h → fst (πHom n h) x) (include-forward f g p)

inclusion-backward : {A B : Pointed₀} (f g : A →∙ B) (p : f ≡ g)
  (n : ℕ) (x : fst (πGr n (fiber∙ g)))
  → fst (πHom n (inclusion f)) (fst (πHom n (Path.inverse-map (cong fiber∙ p))) x)
    ≡ fst (πHom n (inclusion g)) x
inclusion-backward f g p n x =
  sym (Compose.π-compose n (inclusion f) (Path.inverse-map (cong fiber∙ p)) x)
  ∙ cong (λ h → fst (πHom n h) x) (include-backward f g p)
