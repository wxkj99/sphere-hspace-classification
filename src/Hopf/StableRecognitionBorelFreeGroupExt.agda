{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelFreeGroupExt where

-- Extensionality into an arbitrary abelian group for the SAME actual
-- free F2 quotient, so comparisons need only be identified on its basis.

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionBorelHomology using (freeGroup)

on-singles : {X : Type} {G : AbGroup ℓ-zero}
  (f g : AbGroupHom (freeGroup X) G)
  → ((x : X) → fst f (single x) ≡ fst g (single x))
  → (v : F₂ X) → fst f v ≡ fst g v
on-singles {X} {G} f g same = Q.elimProp (λ _ → AbGroupStr.is-set (snd G) _ _) on-list
  where
  plus = AbGroupStr._+_ (snd G)
  on-list : (xs : List X) → fst f Q.[ xs ] ≡ fst g Q.[ xs ]
  on-list [] = IsGroupHom.pres1 (snd f) ∙ sym (IsGroupHom.pres1 (snd g))
  on-list (x ∷ xs) = IsGroupHom.pres· (snd f) (single x) Q.[ xs ]
    ∙ cong₂ plus (same x) (on-list xs)
    ∙ sym (IsGroupHom.pres· (snd g) (single x) Q.[ xs ])
