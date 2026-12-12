{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalPartialTotal where

-- Decode a first block with the actual partial EM decoder and a second
-- block with the original Local coefficient coordinate.  The result is
-- exactly the one original total coordinate in the integral product's
-- degree.  Applies to every target class, not only to products.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelLocalPartialDecoder as Partial
import Hopf.StableRecognitionBorelLocalPartialSelected as Selected
import Hopf.StableRecognitionBorelLocalDecoderBlocks as Blocks
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelLoopFlatten as Flatten
import Hopf.StableRecognitionBorelLoopCollect as Collect
import Hopf.StableRecognitionFiniteLoopConcatenation as Loops
import Hopf.StableRecognitionSmashIntegralPairing as Integral

module At (B : Type) (C : B → AbGroup ℓ-zero) (k j m p : ℕ)
  (right-degree : suc (suc j) ≡ Height.height (suc (suc m)) p) where
  private
    l = suc (suc m)
    count = suc (suc (Height.height k m))
    H = suc (suc (Height.height k j))
    U = suc (suc j)
    module L = Local.At B C
    module P = Partial.At B C
    module S = Selected.At B C
    module D = Blocks.At B C
    module T = Transport.At B C
    module Degree = D.Degrees k l p H U (sym (Flatten.height-two k j)) right-degree
    module Flat = Flatten.At (L.Cochains H)
    module Collected = Collect.At (L.Cochains H)
    coordinate = Integral.loop-coordinate (L.Cochains H) k m
    total-count = Collected.product-count k m

    block : (Ω^ l) ((Ω^ k) (L.Cochains H)) →∙ L.Cochains p
    block = ≃∙map (L.coordinates∙ l p)
      ∘∙ Ω^→ l (T.cast right-degree ∘∙ ≃∙map (P.decode k j))

    block-selected : block ≡ Degree.block
    block-selected = cong (λ f → ≃∙map (L.coordinates∙ l p)
      ∘∙ Ω^→ l (T.cast right-degree ∘∙ f)) (S.selected k j)

  after : π l ((Ω^ k) (L.Cochains H)) → L.H p
  after x = T.value l p U right-degree (fst (πHom (suc m) (≃∙map (P.decode k j))) x)

  target-degree : H ≡ Height.height count p
  target-degree = Degree.degree ∙ cong (λ e → Height.height e p) (sym total-count)

  private
    after-block : (x : π l ((Ω^ k) (L.Cochains H)))
      → after x ≡ ST.map (fst block) x
    after-block = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ x → cong ST.∣_∣₂ (cong (fst (≃∙map (L.coordinates∙ l p)))
        (sym (cong (λ f → fst f x)
          (Ω^→∘∙ l (T.cast right-degree) (≃∙map (P.decode k j)))))))

    collected : (x : π l ((Ω^ k) (L.Cochains H)))
      → subst (λ e → π e (L.Cochains H)) total-count (Iso.fun (fst coordinate) x)
        ≡ ST.map (fst (Loops.collect k l (L.Cochains H))) x
    collected x = cong (subst (λ e → π e (L.Cochains H)) total-count) (Flat.coordinate k m x)
      ∙ fromPathP (λ i → ST.map (fst (Collected.product-path k m i)) x)

  on-coordinate : (x : π l ((Ω^ k) (L.Cochains H)))
    → after x ≡ T.value count p H target-degree (Iso.fun (fst coordinate) x)
  on-coordinate x = after-block x
    ∙ cong (λ f → ST.map (fst f) x) (block-selected ∙ Degree.coordinates)
    ∙ ST.elim {B = λ z → ST.map
        (fst ((D.decode (l + k) p ∘∙ Ω^→ (l + k) (T.cast Degree.degree))
          ∘∙ Loops.collect k l (L.Cochains H))) z
        ≡ T.value (l + k) p H Degree.degree (ST.map (fst (Loops.collect k l (L.Cochains H))) z)}
        (λ _ → ST.isSetPathImplicit) (λ _ → refl) x
    ∙ cong (T.value (l + k) p H Degree.degree) (sym (collected x))
    ∙ T.index count p H target-degree total-count Degree.degree (Iso.fun (fst coordinate) x)

  decoder : (z : fst (πGr (suc (Height.height k m)) (L.Cochains H)))
    → after (Iso.inv (fst coordinate) z) ≡ T.value count p H target-degree z
  decoder z = on-coordinate (Iso.inv (fst coordinate) z)
    ∙ cong (T.value count p H target-degree) (Iso.sec (fst coordinate) z)
