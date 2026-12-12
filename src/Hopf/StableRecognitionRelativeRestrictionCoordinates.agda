{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeRestrictionCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)

-- Transport a genuine product restriction through specified pointed
-- coordinates.  The long coordinates go to canonical long fibers;
-- the short coordinates go from canonical length-one fibers to the
-- original adjacent fibers.  Every inverse point path is retained.
module At (A B C A' B' C' X Y Z X' Y' Z' : Pointed₀)
  (eA : A ≃∙ X) (eB : B ≃∙ Y) (eC : C ≃∙ Z)
  (qA : X' ≃∙ A') (qB : Y' ≃∙ B') (qC : Z' ≃∙ C')
  (rA : A →∙ A') (rB : B →∙ B') (rC : C →∙ C')
  (u : X →∙ X') (v : Y →∙ Y') (w : Z →∙ Z')
  (μ : X ⋀∙ Y →∙ Ω Z) (ν : X' ⋀∙ Y' →∙ Ω Z')
  (square : Ω→ w ∘∙ μ ≡ ν ∘∙ (u ⋀→∙ v))
  (left-square : u ∘∙ ≃∙map eA ≡ ≃∙map (invEquiv∙ qA) ∘∙ rA)
  (right-square : v ∘∙ ≃∙map eB ≡ ≃∙map (invEquiv∙ qB) ∘∙ rB)
  (target-square : w ∘∙ ≃∙map eC ≡ ≃∙map (invEquiv∙ qC) ∘∙ rC)
  (homogeneous : isHomogeneous C') where

  long-pairing : A ⋀∙ B →∙ Ω C
  long-pairing = Ω→ (≃∙map (invEquiv∙ eC)) ∘∙
    (μ ∘∙ (≃∙map eA ⋀→∙ ≃∙map eB))

  short-pairing : A' ⋀∙ B' →∙ Ω C'
  short-pairing = Ω→ (≃∙map qC) ∘∙
    (ν ∘∙ (≃∙map (invEquiv∙ qA) ⋀→∙ ≃∙map (invEquiv∙ qB)))

  private
    post-square : rC ∘∙ ≃∙map (invEquiv∙ eC) ≡ ≃∙map qC ∘∙ w
    post-square = →∙Homogeneous≡ homogeneous (funExt λ z →
      sym (secEq (fst qC) (fst rC (fst (≃∙map (invEquiv∙ eC)) z)))
      ∙ cong (fst (≃∙map qC))
        (sym (cong (λ h → fst h (fst (≃∙map (invEquiv∙ eC)) z)) target-square))
      ∙ cong (λ z → fst (≃∙map qC) (fst w z)) (secEq (fst eC) z))

  restriction : Ω→ rC ∘∙ long-pairing
    ≡ short-pairing ∘∙ (rA ⋀→∙ rB)
  restriction = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ a b →
    sym (cong (λ h → fst h (fst μ (inr (fst (≃∙map eA) a , fst (≃∙map eB) b))))
      (Ω→∘∙ rC (≃∙map (invEquiv∙ eC))))
    ∙ cong (λ h → fst (Ω→ h)
        (fst μ (inr (fst (≃∙map eA) a , fst (≃∙map eB) b)))) post-square
    ∙ cong (λ h → fst h (fst μ (inr (fst (≃∙map eA) a , fst (≃∙map eB) b))))
        (Ω→∘∙ (≃∙map qC) w)
    ∙ cong (fst (Ω→ (≃∙map qC)))
      (cong (λ h → fst h (inr (fst (≃∙map eA) a , fst (≃∙map eB) b))) square
       ∙ cong₂ (λ x y → fst ν (inr (x , y)))
         (cong (λ h → fst h a) left-square)
         (cong (λ h → fst h b) right-square))
