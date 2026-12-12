{-# OPTIONS --safe #-}
module Hopf.IntegerModel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (lUnit; cong-∙)
open import Cubical.Data.Int using (ℤ; pos; negsuc)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.HITs.S1 using (S¹; base; loop; intLoop; intLoop-hom; isGroupoidS¹)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp using (congSuspIso)
open import Cubical.HITs.Truncation using (truncIdempotent≃; trunc-respects-≃)
import Cubical.HITs.EilenbergMacLane1 as B
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM-raw; 0ₖ)
import Cubical.ZCohomology.Base as ZH

-- Both positive-degree models truncate iterated suspensions. It suffices
-- to compare their starting circles, preserving the positive generator.
private
  E = EM ℤAbGroup 1

  into : S¹ → E
  into base = B.embase
  into (loop i) = B.emloop (pos 1) i

  out : E → S¹
  out = B.rec' ℤGroup isGroupoidS¹ base intLoop (λ a b → sym (intLoop-hom a b))

  encode-loop : (z : ℤ) → cong into (intLoop z) ≡ B.emloop z
  encode-loop (pos zero) = sym (B.emloop-1g ℤGroup)
  encode-loop (pos (suc n)) = cong-∙ into (intLoop (pos n)) loop
    ∙ cong (_∙ B.emloop (pos 1)) (encode-loop (pos n))
    ∙ sym (B.emloop-comp ℤGroup (pos n) (pos 1))
  encode-loop (negsuc zero) = sym (B.emloop-sym ℤGroup (pos 1))
  encode-loop (negsuc (suc n)) = cong-∙ into (intLoop (negsuc n)) (sym loop)
    ∙ cong₂ _∙_ (encode-loop (negsuc n)) (sym (B.emloop-sym ℤGroup (pos 1)))
    ∙ sym (B.emloop-comp ℤGroup (negsuc n) (negsuc 0))

  out-into : (x : S¹) → out (into x) ≡ x
  out-into base = refl
  out-into (loop i) j = lUnit loop (~ j) i

  into-out : (x : E) → into (out x) ≡ x
  into-out = B.elimSet ℤGroup {B = λ x → into (out x) ≡ x}
    (λ x → B.emsquash (into (out x)) x) refl (λ z i j → encode-loop z j i)

  rawIso : (k : ℕ) → Iso (S₊ (suc k)) (EM-raw ℤAbGroup (suc k))
  rawIso zero = iso into out into-out out-into
  rawIso (suc k) = congSuspIso (rawIso k)

integer-raw : (k : ℕ) → Iso (S₊ (suc k)) (EM-raw ℤAbGroup (suc k))
integer-raw = rawIso

integer-model : (n : ℕ) → ZH.coHomK n ≃ EM ℤAbGroup n
integer-model zero = idEquiv ℤ
integer-model (suc zero) = compEquiv (truncIdempotent≃ 3 isGroupoidS¹) (isoToEquiv (rawIso 0))
integer-model (suc (suc n)) = trunc-respects-≃ (suc (suc (suc (suc n)))) (isoToEquiv (rawIso (suc n)))

integer-model-point : (n : ℕ) → integer-model n .fst (ZH.coHom-pt n) ≡ 0ₖ {G = ℤAbGroup} n
integer-model-point zero = refl
integer-model-point (suc zero) = refl
integer-model-point (suc (suc n)) = refl
