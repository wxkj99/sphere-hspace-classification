{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionIteratedPointedNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)

-- A finite number of structure squares suffices.  Every composite here
-- is a pointed map, so the finite iteration retains the point paths.
module Sequence (A : ℕ → Pointed₀)
  (raise : (q : ℕ) → A q →∙ Ω (A (suc q))) where

  Raised : (k q : ℕ) → Pointed₀
  Raised zero q = A q
  Raised (suc k) q = Ω (Raised k (suc q))

  iter : (k q : ℕ) → A q →∙ Raised k q
  iter zero q = id∙ (A q)
  iter (suc k) q = Ω→ (iter k (suc q)) ∘∙ raise q

module Natural (A B : ℕ → Pointed₀)
  (raiseA : (q : ℕ) → A q →∙ Ω (A (suc q)))
  (raiseB : (q : ℕ) → B q →∙ Ω (B (suc q)))
  (f : (q : ℕ) → A q →∙ B q)
  (square : (q : ℕ)
    → Ω→ (f (suc q)) ∘∙ raiseA q ≡ raiseB q ∘∙ f q) where

  module S = Sequence A raiseA
  module T = Sequence B raiseB

  lifted : (k q : ℕ) → S.Raised k q →∙ T.Raised k q
  lifted zero q = f q
  lifted (suc k) q = Ω→ (lifted k (suc q))

  opaque
    commutes : (k q : ℕ)
      → lifted k q ∘∙ S.iter k q ≡ T.iter k q ∘∙ f q
    commutes zero q = ∘∙-idˡ (f q) ∙ sym (∘∙-idʳ (f q))
    commutes (suc k) q =
      sym (∘∙-assoc (Ω→ (lifted k (suc q)))
        (Ω→ (S.iter k (suc q))) (raiseA q))
      ∙ cong (_∘∙ raiseA q)
        (sym (Ω→∘∙ (lifted k (suc q)) (S.iter k (suc q)))
         ∙ cong Ω→ (commutes k (suc q))
         ∙ Ω→∘∙ (T.iter k (suc q)) (f (suc q)))
      ∙ ∘∙-assoc (Ω→ (T.iter k (suc q)))
        (Ω→ (f (suc q))) (raiseA q)
      ∙ cong (Ω→ (T.iter k (suc q)) ∘∙_) (square q)
      ∙ sym (∘∙-assoc (Ω→ (T.iter k (suc q))) (raiseB q) (f q))
