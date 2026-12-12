{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashRelativePairingNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πHom)
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

-- Naturality of the original integral relative product, with its
-- specified sphere/loop coordinates.  No characteristic-two argument
-- occurs on these integral groups.
module At (X Y Z X' Y' Z' : Pointed₀)
  (f : X →∙ X') (g : Y →∙ Y') (h : Z →∙ Z')
  (μ : X ⋀∙ Y →∙ Ω Z) (ν : X' ⋀∙ Y' →∙ Ω Z')
  (square : Ω→ h ∘∙ μ ≡ ν ∘∙ (f ⋀→∙ g)) (n m : ℕ) where
  module P = Relative.At X Y Z μ n m
  module Q = Relative.At X' Y' Z' ν n m

  private
    intermediate : X' ⋀∙ Y →∙ Ω Z'
    intermediate = ν ∘∙ (idfun∙ X' ⋀→∙ g)

    factorization : ν ∘∙ (f ⋀→∙ g)
      ≡ intermediate ∘∙ (f ⋀→∙ idfun∙ Y)
    factorization = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) (λ _ _ → refl)

    module F = Input.RelativeFirst X X' Y Z' f intermediate n m
    module G = Input.RelativeSecond X' Y Y' Z' g ν n m
    module H = Post.RelativeAt X Y Z Z' μ h n m

  product : (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
    → fst (πHom (suc P.degree) h) (P.product x y)
      ≡ Q.product (fst (πHom (suc n) f) x) (fst (πHom (suc m) g) y)
  product x y = sym (H.product x y)
    ∙ cong (λ η → Relative.At.product X Y Z' η n m x y) (square ∙ factorization)
    ∙ F.product x y
    ∙ G.product (fst (πHom (suc n) f) x) y
