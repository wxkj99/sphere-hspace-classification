{-# OPTIONS --safe #-}
module Hopf.StableRecognitionLongRelativeCycles where

-- A long relative layer presents exactly the initial classes whose
-- k-image lifts through the long transition. The statement consumes
-- the actual long and short LES and their two naturality squares.
-- It does not infer any higher Leibniz rule from d₂ Leibniz.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.LinearMapDifference using (subtract-reassemble)
open import Hopf.StableRecognitionExactCouple
import Hopf.StableRecognitionImagePullback as IP

record LongDiagram {ℓ : Level} (R : Ring ℓ) : Type (ℓ-suc ℓ) where
  field
    A B C P L E : LeftModule R ℓ
    transition : LeftModuleHom A B
    down : LeftModuleHom B C
    short-j : LeftModuleHom P E
    short-k : LeftModuleHom E B
    long-j : LeftModuleHom P L
    long-k : LeftModuleHom L A
    restrict : LeftModuleHom L E
    short-j-k : ExactAt short-j short-k
    short-k-down : ExactAt short-k down
    long-k-down : ExactAt long-k (compLeftModuleHom transition down)
    j-square : ∀ x → fst restrict (fst long-j x) ≡ fst short-j x
    k-square : ∀ x → fst short-k (fst restrict x)
      ≡ fst transition (fst long-k x)

module Presentation {ℓ : Level} {R : Ring ℓ} (D : LongDiagram R) where
  open LongDiagram D
  private
    module A = LeftModuleStr (snd A)
    module B = LeftModuleStr (snd B)
    module E = LeftModuleStr (snd E)
    module L = LeftModuleStr (snd L)
    module k = IsLeftModuleHom (snd short-k)
    module u = IsLeftModuleHom (snd restrict)

  module Z = IP.Pullback transition short-k

  to-cycles : LeftModuleHom L Z.module-of
  to-cycles = Z.restrict restrict
    (λ x → PT.∣ fst long-k x , sym (k-square x) ∣₁)

  -- A lift of k(e) first gives a long relative class b. The error
  -- e-u(b) lies in ker(k), so short exactness supplies a correction
  -- j(c). The actual long j-map lifts that correction. All lift
  -- eliminations land in a propositionally truncated fiber.
  onto : isSurjection (fst to-cycles)
  onto (e , he) = PT.rec PT.isPropPropTrunc first-lift he
    where
    first-lift : fiber (fst transition) (fst short-k e)
      → PT.∥ fiber (fst to-cycles) (e , he) ∥₁
    first-lift (a , pa) = PT.rec PT.isPropPropTrunc long-lift
      (ExactAt.preimage long-k-down a
        (cong (fst down) pa ∙ ExactAt.zero short-k-down e))
      where
      long-lift : fiber (fst long-k) a
        → PT.∥ fiber (fst to-cycles) (e , he) ∥₁
      long-lift (b , pb) = PT.map correction
        (ExactAt.preimage short-j-k (E._+_ e (E.- (fst restrict b))) error-zero)
        where
        k-value : fst short-k (fst restrict b) ≡ fst short-k e
        k-value = k-square b ∙ cong (fst transition) pb ∙ pa

        error-zero : fst short-k (E._+_ e (E.- (fst restrict b))) ≡ B.0m
        error-zero = k.pres+ e (E.- (fst restrict b))
          ∙ cong (B._+_ (fst short-k e))
              (k.pres- (fst restrict b) ∙ cong B.-_ k-value)
          ∙ B.+InvR (fst short-k e)

        correction : fiber (fst short-j) (E._+_ e (E.- (fst restrict b)))
          → fiber (fst to-cycles) (e , he)
        correction (c , pc) = L._+_ b (fst long-j c) , Z.path
          (u.pres+ b (fst long-j c)
            ∙ cong (E._+_ (fst restrict b)) (j-square c ∙ pc)
            ∙ E.+Comm (fst restrict b) (E._+_ e (E.- (fst restrict b)))
            ∙ subtract-reassemble E e (fst restrict b))

  actual-image-criterion : (e : fst E)
    → PT.∥ fiber (fst restrict) e ∥₁
      ≃ PT.∥ fiber (fst transition) (fst short-k e) ∥₁
  actual-image-criterion e = propBiimpl→Equiv
    PT.isPropPropTrunc PT.isPropPropTrunc
    (PT.map (λ { (x , p) → fst long-k x ,
      sym (k-square x) ∙ cong (fst short-k) p }))
    (λ h → PT.map (λ { (x , p) → x , cong fst p }) (onto (e , h)))
