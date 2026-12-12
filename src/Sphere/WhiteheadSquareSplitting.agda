{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareSplitting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Data.Int using (ℤ; pos; abs)
import Cubical.Data.Int as Z
import Cubical.Data.Nat as N
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant-π')
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·)
open import Sphere.Assembly using (G; πAb)
open import Sphere.Endgame using
  (P₇; E₆; sphere₃; sphere₄; total₇; ν₄; module HopfBoundary;
   hopf-boundary-kernel-image; module KernelComplement; sphere-total-generates; suspension-natural)
import Sphere.LInput as L
import Sphere.MooreAlgebra
import Sphere.HopfOne as One

Split : fst P₇ → Type₀
Split x = PT.∥ Σ[ κ ∈ fst G ] Σ[ m ∈ ℤ ]
  x ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄) ∥₁

-- Step 1 before H is applied. The possible coordinate sign is absorbed
-- into the choice of κ. No assertion that the sign is positive is made.
opaque
  hopf-splitting : (x : fst P₇) → Split x
  hopf-splitting x = choose HopfBoundary.section-sign
    where
    AX AB : AbGroup ℓ-zero
    AX = πAb 4 L.X
    AB = πAb 5 L.B
    ex : GroupEquiv (π'Gr 5 L.X) (π'Gr 5 (S₊∙ 3))
    ex = π'Iso 5 sphere₃
    eb : GroupEquiv (π'Gr 6 L.B) (π'Gr 6 (S₊∙ 4))
    eb = π'Iso 6 sphere₄
    xB : fst AB
    xB = invEq (fst eb) x
    d : AbGroupHom AB AX
    d = HopfBoundary.boundary
    E : AbGroupHom AX AB
    E = suspMapπ'Hom 5

    image-generator : (t : π' 7 L.T)
      → Σ[ m ∈ ℤ ] fst (fst eb) (fst (π'∘∙Hom 6 L.pr) t)
        ≡ (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    image-generator t = fst gen ,
      sym (Sphere.MooreAlgebra.postcompose-classes 6 (≃∙map sphere₄) L.pr t)
        ∙ snd gen
        ∙ cong (fst gen ℤ[ π'Gr 6 (S₊∙ 4) ]·_)
            (cong ST.∣_∣₂ (∘∙-assoc (≃∙map sphere₄) L.pr (≃∙map (invEquiv∙ total₇))))
      where
      gen : Σ[ m ∈ ℤ ] fst (π'∘∙Hom 6 (≃∙map sphere₄ ∘∙ L.pr)) t
        ≡ (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ST.∣ (≃∙map sphere₄ ∘∙ L.pr) ∘∙ ≃∙map (invEquiv∙ total₇) ∣₂)
      gen = sphere-total-generates 6 L.T (S₊∙ 4) total₇ (≃∙map sphere₄ ∘∙ L.pr) t

    from-k : (k : fst AX) → fst d (fst E k) ≡ fst d xB → Split x
    from-k k dk = PT.map finish (hopf-boundary-kernel-image z dz)
      where
      complement-data : Σ[ z ∈ fst AB ] (fst d z ≡ 1π' 6)
        × (xB ≡ AbGroupStr._+_ (snd AB) (fst E k) z)
      complement-data = KernelComplement.complement AX AB E d xB k dk
      z : fst AB
      z = fst complement-data
      dz : fst d z ≡ 1π' 6
      dz = fst (snd complement-data)
      finish : Σ[ t ∈ π' 7 L.T ] fst (π'∘∙Hom 6 L.pr) t ≡ z
        → Σ[ κ ∈ fst G ] Σ[ m ∈ ℤ ]
          x ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
      finish (t , tz) = fst (fst ex) k , fst gen ,
        sym (secEq (fst eb) x)
          ∙ cong (fst (fst eb)) (snd (snd complement-data))
          ∙ IsGroupHom.pres· (snd eb) (fst E k) z
          ∙ cong₂ (AbGroupStr._+_ (snd P₇))
              (suspension-natural 5 (≃∙map sphere₃) k)
              (cong (fst (fst eb)) (sym tz) ∙ snd gen)
        where
        gen : Σ[ m ∈ ℤ ] fst (fst eb) (fst (π'∘∙Hom 6 L.pr) t)
          ≡ (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
        gen = image-generator t

    choose :
      ((x : fst AX) → fst d (fst E x) ≡ x)
      ⊎ ((x : fst AX) → fst d (fst E x) ≡ AbGroupStr.-_ (snd AX) x)
      → Split x
    choose (inl p) = from-k (fst d xB) (p (fst d xB))
    choose (inr p) = from-k (AbGroupStr.-_ (snd AX) (fst d xB))
      (p (AbGroupStr.-_ (snd AX) (fst d xB))
        ∙ GroupTheory.invInv (AbGroup→Group AX) (fst d xB))

opaque
  split-coefficient-abs : (x : fst P₇) → abs (HopfInvariant-π' 2 x) ≡ 1
    → (κ : fst G) (m : ℤ)
    → x ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    → abs m ≡ 1
  split-coefficient-abs x odd κ m split =
    sym (N.·-identityʳ (abs m))
      ∙ cong (N._·_ (abs m)) (sym One.HopfOne)
      ∙ sym (Z.abs· m (HopfInvariant-π' 2 ν₄))
      ∙ cong abs (sym hopf-equation) ∙ odd
    where
    H : GroupHom (π'Gr 6 (S₊∙ 4)) ℤGroup
    H = GroupHom-HopfInvariant-π' 2
    hopf-equation : HopfInvariant-π' 2 x ≡ Z._·_ m (HopfInvariant-π' 2 ν₄)
    hopf-equation = cong (fst H) split
      ∙ IsGroupHom.pres· (snd H) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
      ∙ cong₂ Z._+_ (L.L3 κ) (homPresℤ· H ν₄ m)
      ∙ Z.+Comm (pos 0) (m ℤ[ ℤGroup ]· HopfInvariant-π' 2 ν₄)
      ∙ sym (ℤ·≡· m (HopfInvariant-π' 2 ν₄))

  split-coefficient-sign : (x : fst P₇) → abs (HopfInvariant-π' 2 x) ≡ 1
    → (κ : fst G) (m : ℤ)
    → x ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    → (m ≡ pos 1) ⊎ (m ≡ Z.negsuc 0)
  split-coefficient-sign x odd κ m split = Z.abs→⊎ m 1 (split-coefficient-abs x odd κ m split)

