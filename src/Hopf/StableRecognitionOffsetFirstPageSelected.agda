{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetFirstPageSelected where

-- The physical decoder is EXACTLY the pre-existing BorelFirstPage
-- selected ordinary decoder.  Its two opaque Nat transports and the
-- selected native path-iso are explicitly normalized, then the same
-- additive inverse is used to fold arbitrary native product targets.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates; offset; guard)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Coordinates
import Hopf.StableRecognitionOffsetFirstPagePhysical as Decoder
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Additive
import Hopf.StableRecognitionSetLinearCoordinates as SetCoordinates
import Hopf.StableRecognitionBorelFirstPage as First

module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (D p q : ℕ)
  (total : p + q ≤ guard D) where
  private
    module C = Coordinates.At B F connected p q
    module Q = Decoder.At B F connected p q
    module P = Physical.Sections (typ B) F
    module O = First.At B F connected D p q total
    module Indices = SetCoordinates.On (isSet× isSetℕ isSetℕ)
      (λ v → Pages.Sections.E (typ B) F (offset D) 0 (fst v) (snd v))

  position : Coordinates (offset D) 0 p q
  position = O.position

  coordinate-value : (x : fst (P.page (offset D) 0 p q))
    → fst (LinearIso.forward (P.coordinate position)) x ≡ x
  coordinate-value x = Indices.coherent
      (λ i → Shift.selected-a position i , Shift.selected-k position i) refl x
    ∙ Indices.forward-refl x

  opaque
    unfolding First.At.ordinary
    native-ordinary : C.ordinary (offset D , position) ≡ O.ordinary
    native-ordinary = cong₂
      (λ (height : O.N.M ≡ offset D) (stage : O.N.a ≡ Coordinates.a position)
        → subst2 (λ M a → GroupIso
          (LeftModule→Group (Pages.Sections.E (typ B) F M 0 a O.j)) C.TargetGroup)
          height stage O.O.actual-first-page)
      (isSetℕ _ _ (C.height-position position) O.height-position)
      (isSetℕ _ _ (C.stage-position position) O.stage-position)

  selected-coordinate : (x : fst (P.page (offset D) 0 p q))
    → Q.decode (offset D , position) x ≡ Iso.fun (fst O.ordinary) x
  selected-coordinate x = cong (Iso.fun (fst (C.ordinary (offset D , position))))
      (coordinate-value x)
    ∙ cong (λ e → Iso.fun (fst e) x) native-ordinary

  literal-inverse : (amount : ℕ)
    (x : fst (P.page (amount + offset D) 0 p q))
    → Iso.fun (fst O.ordinary)
        (fst (Additive.At.map (typ B) F amount (offset D) 0 p q) x)
      ≡ Q.decode (amount + offset D , Shift.shift amount position) x
  literal-inverse amount x = sym (selected-coordinate
      (fst (Additive.At.map (typ B) F amount (offset D) 0 p q) x))
    ∙ Q.literal-inverse amount (offset D , position) x

  fold-native : (amount : ℕ) (d : Coordinates (amount + offset D) 0 p q)
    (x : fst (C.module-at (amount + offset D , d)))
    → Iso.fun (fst O.ordinary)
        (fst (Additive.At.map (typ B) F amount (offset D) 0 p q)
          (fst (LinearIso.backward (P.coordinate d)) x))
      ≡ Iso.fun (fst (C.ordinary (amount + offset D , d))) x
  fold-native amount d x = sym (selected-coordinate
      (fst (Additive.At.map (typ B) F amount (offset D) 0 p q)
        (fst (LinearIso.backward (P.coordinate d)) x)))
    ∙ Q.fold-native amount position d x
