{-# OPTIONS --safe #-}
module Hopf.MilnorZetaActionEmbedding where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Vec.Base using (Vec; _∷_; map; compMap)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorPolynomialReindex as Reindex
import Hopf.MilnorPolynomialSubstitution as Evaluation
import Hopf.MilnorPolynomialCompose as Compose
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorZetaActionPolynomial as Action
open import Hopf.MilnorPolynomialProfiles using (atom)

module At (N : ℕ) where
  open Action.At N public
  module E = Reindex.Linear N (suc N) (0 ∷_)
  embeddingHom : CommRingHom P.ring D.T.ring
  embeddingHom = E.ringHom refl (λ rs ss → refl)
  module Natural = Evaluation.Natural P.constants embeddingHom
  open CommRingStr (snd D.T.ring) using () renaming (_+_ to _⊞_; _·_ to _⊗_)
  open Exponentiation D.T.ring

  private
    images : map E.map P.variables ≡ L.images
    images = sym (compMap E.map P.monomial (Generators.basis N))
      ∙ cong (map (λ rs → D.T.monomial (0 ∷ rs))) (sym (Action.generate-atoms N))
      ∙ Action.generate-map (λ rs → D.T.monomial (0 ∷ rs)) N (λ c → atom N (suc c))

  opaque
    reindex-lift : ∀ p → E.map p ≡ lift p
    reindex-lift p = cong E.map (sym (P.identity p))
      ∙ Natural.evaluation N P.variables p
      ∙ Compose.change-constants D.T.ring Natural.composite D.T.constants (λ c → refl)
        N (map E.map P.variables) p
      ∙ cong (λ xs → Evaluation.Evaluate.evaluate D.T.ring D.T.constants N xs p) images

    lift-reindex : ∀ p → lift p ≡ E.map p
    lift-reindex p = sym (reindex-lift p)

    lift-on-monomial : ∀ rs → lift (P.monomial rs) ≡ D.T.monomial (0 ∷ rs)
    lift-on-monomial rs = lift-reindex (P.monomial rs)

    generator : ∀ c → suc c ≤ N → D.total (Q.toZeta (xi (suc c)))
      ≡ E.map (Q.toZeta (xi (suc c)))
        ⊞ ((D.parameter ^ pow2 c) ⊗ D.total (Q.toZeta (xi c)))
    generator c small = on-generator c small
      ∙ cong (_⊞ ((D.parameter ^ pow2 c) ⊗ D.total (Q.toZeta (xi c))))
        (lift-reindex (Q.toZeta (xi (suc c))))
