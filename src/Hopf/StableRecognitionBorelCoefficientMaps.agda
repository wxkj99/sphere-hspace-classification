{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelCoefficientMaps where

-- Exact functoriality of the actual EM-induced coefficient maps,
-- including the zero coefficient homomorphism.  The latter is factored
-- through the genuine empty product group, whose EM space is contractible.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroupStr)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; GroupHom≡; trivGroupHom; idGroupHom; compGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (inducedFun-EM; inducedFun-EM-id; inducedFun-EM-comp; inducedFun-EM0ₖ)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionEMFiniteProducts as Product
import Hopf.StableRecognitionFiniteCoefficientCoordinates as Coefficient

module EmptyProduct = Product.At 0 (λ ())

empty-em-contractible : (p : ℕ) → isContr (EM EmptyProduct.Product p)
empty-em-contractible p = isOfHLevelRespectEquiv 0
  (invEquiv (fst (EmptyProduct.equivalence p)))
  ((λ ()) , λ f → funExt λ ())

module Zero (G H : AbGroup ℓ-zero) where
  into : AbGroupHom G EmptyProduct.Product
  fst into x = λ ()
  snd into = makeIsGroupHom (λ x y → funExt λ ())

  out : AbGroupHom EmptyProduct.Product H
  out = trivGroupHom

  factorization : compGroupHom into out ≡ trivGroupHom
  factorization = GroupHom≡ refl

  em-zero : (p : ℕ) (x : EM G p) → inducedFun-EM {G' = G} {H' = H} trivGroupHom p x ≡ 0ₖ p
  em-zero p x = cong (λ f → inducedFun-EM {G' = G} {H' = H} f p x) (sym factorization)
    ∙ inducedFun-EM-comp into out p x
    ∙ cong (inducedFun-EM out p) (isContr→isProp (empty-em-contractible p) _ _)
    ∙ inducedFun-EM0ₖ {ϕ = out} p

module At (A : Type) (p : ℕ) where
  map : {G H : AbGroup ℓ-zero} → AbGroupHom G H → E.coHom p G A → E.coHom p H A
  map f = Coefficient.CoefficientMap.map A p f

  identity : {G : AbGroup ℓ-zero} (x : E.coHom p G A) → map idGroupHom x ≡ x
  identity = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ST.∣_∣₂ (funExt λ a → inducedFun-EM-id p (u a))

  composition : {G H L : AbGroup ℓ-zero} (f : AbGroupHom G H) (g : AbGroupHom H L)
    (x : E.coHom p G A) → map (compGroupHom f g) x ≡ map g (map f x)
  composition f g = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ST.∣_∣₂ (funExt λ a → inducedFun-EM-comp f g p (u a))

  zero : {G H : AbGroup ℓ-zero} (x : E.coHom p G A)
    → map {G = G} {H = H} trivGroupHom x ≡ E.0ₕ p
  zero {G} {H} = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ST.∣_∣₂ (funExt λ a → Zero.em-zero G H p (u a))
