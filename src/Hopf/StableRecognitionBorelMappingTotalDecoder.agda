{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingTotalDecoder where

-- The two-block cup decoder is the ORIGINAL total Mapping coordinate.
-- All high-degree paths and the integral pairing's loop coordinate are
-- explicit.  This theorem applies to every target pi class, not only
-- to products or to a chosen family of representatives.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πGr)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionFiniteLoopConcatenation as Loops
import Hopf.StableRecognitionBorelLoopFlatten as Flatten
import Hopf.StableRecognitionBorelLoopCollect as Collect
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingSmashSecond as First
import Hopf.StableRecognitionBorelMappingCupLeft as Left
import Hopf.StableRecognitionBorelMappingCupSelected as Cast
import Hopf.StableRecognitionBorelMappingProductCup as Original
import Hopf.StableRecognitionBorelMappingDecoderBlocks as Blocks
import Hopf.StableRecognitionBorelMappingCoefficientTransport as Coefficient

module At (A : Type) (m n j p q : ℕ)
  (right-degree : suc m ≡ Mapping.height (suc (suc j)) q) where
  private
    k = suc (suc n)
    l = suc (suc j)
    d = Mapping.height k j
    total = suc (suc d)
    t = p +' q
    H = Mapping.height k p +' suc m
    U = p +' suc m
    module M = Mapping.At A
    module C = Cast.At A
    module L = Left.At A
    module F = First.At A m
    module S = Native.At A (Mapping.height k p) (suc m)
    module P = Integral.At S.X S.Y S.Z S.smash n j
    module O = Original.At A m n j p q right-degree
    module T = Coefficient.At A
    module Flat = Flatten.At S.Z
    module CollectZ = Collect.At S.Z
    module B = Blocks.At A
    α = C.Right.high-degree m k p
    middle = cong (p +'_) right-degree
    last = L.high-degree p l q
    β = middle ∙ last
    module D = B.Degrees k l t H U α β
    count = CollectZ.product-count k j
    coordinate = Integral.loop-coordinate S.Z k j

    predecoder : (Ω^ l) ((Ω^ k) S.Z) →∙ Mapping.Mapping A t
    predecoder = B.decode l t ∘∙
      (Ω^→ l (C.cast last) ∘∙
        (Ω^→ l (C.cast middle) ∘∙ Ω^→ l (F.target-decode k p)))

    after : π l ((Ω^ k) S.Z) → Cohomology.coHom t ℤ/2 A
    after x = Iso.fun (M.coordinates l t)
      (ST.map (fst (Ω^→ l (C.cast last)))
        (ST.map (fst (Ω^→ l (C.cast middle)))
          (ST.map (fst (Ω^→ l (F.target-decode k p))) x)))

    inner-selected : C.cast last ∘∙ (C.cast middle ∘∙ F.target-decode k p)
      ≡ C.cast β ∘∙ D.first-block
    inner-selected = sym (∘∙-assoc (C.cast last) (C.cast middle) (F.target-decode k p))
      ∙ cong (_∘∙ F.target-decode k p) (C.cast-compose middle last)
      ∙ cong (C.cast β ∘∙_) (C.Right.native-selected m k p)

    preselected : predecoder ≡ D.block
    preselected = cong (B.decode l t ∘∙_)
      (cong (Ω^→ l (C.cast last) ∘∙_)
          (sym (Ω^→∘∙ l (C.cast middle) (F.target-decode k p)))
       ∙ sym (Ω^→∘∙ l (C.cast last) (C.cast middle ∘∙ F.target-decode k p))
       ∙ cong (Ω^→ l) inner-selected)

    on-nested : (x : π l ((Ω^ k) S.Z))
      → fst O.decoder (Iso.fun (fst coordinate) x) ≡ ST.map (fst predecoder) x
    on-nested x = cong after (Iso.ret (fst coordinate) x)
      ∙ ST.elim {B = λ z → after z ≡ ST.map (fst predecoder) z}
          (λ _ → ST.isSetPathImplicit) (λ _ → refl) x

    selected-nested : (x : π l ((Ω^ k) S.Z))
      → fst O.decoder (Iso.fun (fst coordinate) x)
        ≡ T.value (l + k) t H D.degree (ST.map (fst (Loops.collect k l S.Z)) x)
    selected-nested x = on-nested x
      ∙ cong (λ f → ST.map (fst f) x) preselected
      ∙ cong (λ f → ST.map (fst f) x) D.coordinates
      ∙ ST.elim {B = λ z →
          ST.map (fst ((B.decode (l + k) t ∘∙ Ω^→ (l + k) (C.cast D.degree))
            ∘∙ Loops.collect k l S.Z)) z
          ≡ T.value (l + k) t H D.degree (ST.map (fst (Loops.collect k l S.Z)) z)}
          (λ _ → ST.isSetPathImplicit) (λ _ → refl) x

    collected : (x : π l ((Ω^ k) S.Z))
      → subst (λ e → π e S.Z) count (Iso.fun (fst coordinate) x)
        ≡ ST.map (fst (Loops.collect k l S.Z)) x
    collected x = cong (subst (λ e → π e S.Z) count) (Flat.coordinate k j x)
      ∙ fromPathP (λ i → ST.map (fst (CollectZ.product-path k j i)) x)

  target-degree : H ≡ Mapping.height total t
  target-degree = D.degree ∙ cong (λ e → Mapping.height e t) (sym count)

  opaque
    on-coordinate : (x : π l ((Ω^ k) S.Z))
      → fst O.decoder (Iso.fun (fst coordinate) x)
        ≡ T.value total t H target-degree (Iso.fun (fst coordinate) x)
    on-coordinate x = selected-nested x
      ∙ cong (T.value (l + k) t H D.degree) (sym (collected x))
      ∙ T.index total t H target-degree count D.degree (Iso.fun (fst coordinate) x)

    decoder : (z : fst (πGr (suc d) S.Z))
      → fst O.decoder z ≡ T.value total t H target-degree z
    decoder z = cong (fst O.decoder) (sym (Iso.sec (fst coordinate) z))
      ∙ on-coordinate (Iso.inv (fst coordinate) z)
      ∙ cong (T.value total t H target-degree) (Iso.sec (fst coordinate) z)

    product : (x : fst (πGr (suc n) S.X)) (y : fst (πGr (suc j) S.Y))
      → T.value total t H target-degree (P.product x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = q}
          (fst O.left-coordinate x) (fst O.right-coordinate y)
    product x y = sym (decoder (P.product x y)) ∙ O.product x y
