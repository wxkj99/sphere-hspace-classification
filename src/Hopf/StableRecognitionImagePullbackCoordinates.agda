{-# OPTIONS --safe #-}
module Hopf.StableRecognitionImagePullbackCoordinates where

-- Actual changes of source, target, and center coordinates induce an
-- actual linear isomorphism on the image-pullback cycle modules.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionImagePullback as Pullback

module Change {ℓ : Level} {R : Ring ℓ}
  {A B E A' B' E' : LeftModule R ℓ}
  (i : LeftModuleHom A B) (k : LeftModuleHom E B)
  (i' : LeftModuleHom A' B') (k' : LeftModuleHom E' B')
  (a : LinearIso A A') (b : LinearIso B B') (e : LinearIso E E')
  (i-square : ∀ x → fst i' (fst (LinearIso.forward a) x)
    ≡ fst (LinearIso.forward b) (fst i x))
  (k-square : ∀ x → fst k' (fst (LinearIso.forward e) x)
    ≡ fst (LinearIso.forward b) (fst k x)) where
  module S = Pullback.Pullback i k
  module T = Pullback.Pullback i' k'

  forward : LeftModuleHom S.module-of T.module-of
  forward = T.restrict (compLeftModuleHom S.inclusion (LinearIso.forward e))
    (λ x → PT.map (λ { (v , pv) → fst (LinearIso.forward a) v ,
      i-square v ∙ cong (fst (LinearIso.forward b)) pv ∙ sym (k-square (fst x)) }) (snd x))

  backward : LeftModuleHom T.module-of S.module-of
  backward = S.restrict (compLeftModuleHom T.inclusion (LinearIso.backward e))
    (λ x → PT.map (λ { (v , pv) → fst (LinearIso.backward a) v ,
      injective _ _
        (sym (i-square (fst (LinearIso.backward a) v))
          ∙ cong (fst i') (LinearIso.section a v) ∙ pv
          ∙ sym (cong (fst k') (LinearIso.section e (fst x)))
          ∙ k-square (fst (LinearIso.backward e) (fst x))) }) (snd x))
    where
    injective : ∀ x y → fst (LinearIso.forward b) x ≡ fst (LinearIso.forward b) y → x ≡ y
    injective x y p = sym (LinearIso.retract b x)
      ∙ cong (fst (LinearIso.backward b)) p ∙ LinearIso.retract b y

  coordinate : LinearIso S.module-of T.module-of
  coordinate .LinearIso.forward = forward
  coordinate .LinearIso.backward = backward
  coordinate .LinearIso.section x = T.path (LinearIso.section e (fst x))
  coordinate .LinearIso.retract x = S.path (LinearIso.retract e (fst x))
