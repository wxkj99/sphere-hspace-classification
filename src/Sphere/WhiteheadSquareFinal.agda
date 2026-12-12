{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareFinal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
open import Cubical.Data.Fin using (fone; fzero; isSetFin)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant-π')
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Instances.IntMod using (-Const-ℤ/2)
open import Sphere.Assembly using (G)
open import Sphere.Endgame using (P₇; E₆; ν₄; WhiteheadSquareNotEven)
open import Sphere.WhiteheadSquareAxioms using (SqAxioms)
open import Sphere.WhiteheadSquareDetection using (OddHopfCupDetection)
open import Sphere.WhiteheadSquareAssembly using (WhiteheadSquare-from-A5-and-HopfCup)
open import Sphere.WhiteheadSquareSplitting
open import Sphere.WhiteheadSquareHopfBase
open import Sphere.WhiteheadSquareHopfSusp
open import Sphere.WhiteheadSquareHopfHom

opaque
  signed-one-mod2 : (m : ℤ) → (m ≡ pos 1) ⊎ (m ≡ negsuc 0)
    → (m ℤ[ AbGroup→Group ℤ/2 ]· fone) ≡ fone
  signed-one-mod2 m (inl p) = cong (_ℤ[ AbGroup→Group ℤ/2 ]· fone) p
    ∙ AbGroupStr.+IdR (snd ℤ/2) fone
  signed-one-mod2 m (inr p) = cong (_ℤ[ AbGroup→Group ℤ/2 ]· fone) p
    ∙ -Const-ℤ/2 fone

module Detector
  (D : GroupHom (π'Gr 6 (S₊∙ 4)) (AbGroup→Group ℤ/2))
  (susp-zero : (κ : fst G) → fst D (fst E₆ κ) ≡ fzero)
  (nu-one : fst D ν₄ ≡ fone) where
  opaque
    on-split : (x : fst P₇) → abs (HopfInvariant-π' 2 x) ≡ 1
      → (κ : fst G) (m : ℤ)
      → x ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
      → fst D x ≡ fone
    on-split x odd κ m split = cong (fst D) split
      ∙ IsGroupHom.pres· (snd D) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
      ∙ cong₂ (AbGroupStr._+_ (snd ℤ/2)) (susp-zero κ)
        (homPresℤ· D ν₄ m ∙ cong (m ℤ[ AbGroup→Group ℤ/2 ]·_) nu-one)
      ∙ AbGroupStr.+IdL (snd ℤ/2) (m ℤ[ AbGroup→Group ℤ/2 ]· fone)
      ∙ signed-one-mod2 m (split-coefficient-sign x odd κ m split)

    on-odd-Hopf : (x : fst P₇) → abs (HopfInvariant-π' 2 x) ≡ 1 → fst D x ≡ fone
    on-odd-Hopf x odd = PT.rec (isSetFin _ _)
      (λ { (κ , m , split) → on-split x odd κ m split }) (hopf-splitting x)

opaque
  h₂-odd-Hopf : (x : fst P₇) → abs (HopfInvariant-π' 2 x) ≡ 1 → h₂ x ≡ fone
  h₂-odd-Hopf x odd = sym (h₂-hom-formula x)
    ∙ Detector.on-odd-Hopf h₂-hom
      (λ κ → h₂-hom-formula (fst E₆ κ) ∙ h₂-suspension κ)
      (h₂-hom-formula ν₄ ∙ h₂-ν) x odd

  odd-Hopf-cup : OddHopfCupDetection
  odd-Hopf-cup f odd = PT.∣ h₂-one→witness f (h₂-odd-Hopf ST.∣ f ∣₂ odd) ∣₁

  WhiteheadSquare-from-A5 : SqAxioms → WhiteheadSquareNotEven
  WhiteheadSquare-from-A5 ops = WhiteheadSquare-from-A5-and-HopfCup ops odd-Hopf-cup
