{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionFamilyShift where

-- A specified section coordinate follows its actual domain family
-- path.  On coefficient sections the codomain path is the literal
-- pointwise EM cast, with the same basepoint proof up to pointed path.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup using (AbGroup)
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C
    module T = Transport.At B C

  cast-carry : {n m : ℕ} (e : n ≡ m)
    → T.cast e ≡ Carry.carry (cong L.Cochains e)
  cast-carry {n} = J (λ m e → T.cast e ≡ Carry.carry (cong L.Cochains e))
    (T.cast-refl n ∙ sym (Carry.carry-refl (L.Cochains n)))

  opaque
    coordinate : (P : ℕ → Pointed₀) (height : ℕ → ℕ)
      (f : (n : ℕ) → P n →∙ L.Cochains (height n)) {n m : ℕ} (e : n ≡ m)
      → T.cast (cong height e) ∘∙ f n ≡ f m ∘∙ Carry.carry (cong P e)
    coordinate P height f {n} e = cong (_∘∙ f n) (cast-carry (cong height e))
      ∙ Carry.natural P (λ a → L.Cochains (height a)) f e
