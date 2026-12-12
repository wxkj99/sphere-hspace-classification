{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionProductShift where

-- Perform the complete target-degree carry of a section product in
-- small arbitrary spaces; the concrete Whitehead instance then only
-- supplies its already proved whole square and pointwise cup shape.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; isSetℕ)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelSectionCoordinateShift as Shift

module At (B : Type) (C : B → AbGroup ℓ-zero) (input middle output : ℕ)
  (old : input ≡ middle) (new : input ≡ output)
  (X Y Z U V : Pointed₀)
  (left : X →∙ U) (right : Y →∙ V)
  (original-target : Z →∙ Local.At.Cochains B C (suc middle))
  (μ : X ⋀∙ Y →∙ Ω Z)
  (ν : U ⋀∙ V →∙ Local.At.Cochains B C middle)
  (ρ : U ⋀∙ V →∙ Local.At.Cochains B C input)
  (shape : ν ≡ Transport.At.cast B C old ∘∙ ρ)
  (given : (≃∙map (Local.At.step B C middle) ∘∙ Ω→ original-target) ∘∙ μ
    ≡ ν ∘∙ (left ⋀→∙ right)) where
  private
    module L = Local.At B C
    module T = Transport.At B C

  carry : middle ≡ output
  carry = sym old ∙ new

  target : Z →∙ L.Cochains (suc output)
  target = T.cast (cong suc carry) ∘∙ original-target

  private
    cast-standard : T.cast carry ∘∙ ν ≡ T.cast new ∘∙ ρ
    cast-standard = cong (T.cast carry ∘∙_) shape
      ∙ sym (∘∙-assoc (T.cast carry) (T.cast old) ρ)
      ∙ cong (_∘∙ ρ)
          (T.cast-compose old carry ∙ cong T.cast (isSetℕ input output (old ∙ carry) new))

  opaque
    square : (≃∙map (L.step output) ∘∙ Ω→ target) ∘∙ μ
      ≡ (T.cast new ∘∙ ρ) ∘∙ (left ⋀→∙ right)
    square = cong (_∘∙ μ) (Shift.At.target B C carry Z original-target)
      ∙ ∘∙-assoc (T.cast carry) (≃∙map (L.step middle) ∘∙ Ω→ original-target) μ
      ∙ cong (T.cast carry ∘∙_) given
      ∙ sym (∘∙-assoc (T.cast carry) ν (left ⋀→∙ right))
      ∙ cong (_∘∙ (left ⋀→∙ right)) cast-standard
