{-# OPTIONS --safe #-}
module Hopf.StableRecognitionKernelRespectFromProduct where

-- Kernel compatibility is a consequence of a representative formula
-- for an already constructed bilinear product.  In the page induction
-- the latter is the genuine preceding homology product; these are not
-- additional, independently assumed kernel witnesses.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowTransfer using (KernelRespect)

from-product : ∀ {ℓ} {R : Ring ℓ}
  {A B C A' B' C' : LeftModule R ℓ}
  (f : LeftModuleHom A A') (g : LeftModuleHom B B') (h : LeftModuleHom C C')
  (raw : Bilinear A B C) (page : Bilinear A' B' C')
  → (∀ x y → fst h (Bilinear.value raw x y)
      ≡ Bilinear.value page (fst f x) (fst g y))
  → KernelRespect f g h raw
from-product f g h raw page square .KernelRespect.left x vanishes y = square x y
  ∙ cong (λ z → Bilinear.value page z (fst g y)) vanishes
  ∙ IsLeftModuleHom.pres0 (Bilinear.left page (fst g y))
from-product f g h raw page square .KernelRespect.right y vanishes x = square x y
  ∙ cong (Bilinear.value page (fst f x)) vanishes
  ∙ IsLeftModuleHom.pres0 (Bilinear.right page (fst f x))
