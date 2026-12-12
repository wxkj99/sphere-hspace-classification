{-# OPTIONS --safe --lossy-unification #-}
module Hopf.HopfReducedProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; lUnit; rUnit)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _×∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
import Cubical.HITs.Pushout as PO
import Cubical.HITs.Join as Join
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; SmashJoinIso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1; EM→ΩEM+1-hom)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as EMG
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Sphere.WhiteheadSquareAxioms using (suspend-class; suspend-representative)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv; suspensionEquiv-formula)
import Hopf.TripleJoinBase as Triple
import Hopf.HopfCofiberSequence as Sequence

private
  H : ℕ → Type → Type
  H n = E.coHom n ℤ/2
  pull : ∀ {A B : Type} n → (A → B) → H n B → H n A
  pull = E.coHomFun {G = ℤ/2}
  plus : ∀ {A : Type} n → H n A → H n A → H n A
  plus n = E._+ₕ_ {n = n} {G = ℤ/2}

  pull-comp : ∀ {A B C : Type} n (f : A → B) (g : B → C) (u : H n C)
    → pull n f (pull n g u) ≡ pull n (λ x → g (f x)) u
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  suspend-pull : ∀ {A B : Type} n (f : A → B) (u : H n B)
    → pull (suc n) (suspFun f) (suspend-class n u) ≡ suspend-class n (pull n f u)
  suspend-pull n f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong ST.∣_∣₂ (funExt λ where
      north → refl
      south → refl
      (merid a i) → refl)

module At (X : Pointed₀) (connected : isConnected 4 (typ X)) where
  module T = Triple.Finite (typ X) (pt X)
  module S = Sequence.At X connected
  G = Ω X
  Smash = G ⋀ G
  model : Iso (Susp Smash) (Join.join (typ G) (typ G))
  model = SmashJoinIso

  -- The two join variables occur in the opposite order in the Hopf
  -- construction. The formula records that order instead of silently
  -- asserting commutativity of loop multiplication.
  opposite : typ G × typ G → typ G
  opposite (a , b) = b ∙ a

  private
    raw : Susp Smash → Susp (typ G)
    raw s = T.hopf (Iso.fun model s)
    raw-product : Susp (typ G × typ G) → Susp (typ G)
    raw-product s = raw (suspFun PO.inr s)

    coordinate-section : (z : H 4 Smash)
      → pull 5 (Iso.fun model) (fst S.join-coordinate z) ≡ suspend-class 4 z
    coordinate-section z = inverse (fst (fst (suspensionEquiv 3 (G ⋀∙ G))) z)
      ∙ suspensionEquiv-formula 3 (G ⋀∙ G) z
      where
      inverse : (u : H 5 (Susp Smash))
        → pull 5 (Iso.fun model) (pull 5 (Iso.inv model) u) ≡ u
      inverse = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (funExt λ s → cong f (Iso.ret model s))

    up-reduced : (a : H 4 (typ G))
      → suspend-class 4 (S.reduced a) ≡ pull 5 raw (suspend-class 4 a)
    up-reduced a = sym (coordinate-section (S.reduced a))
      ∙ cong (pull 5 (Iso.fun model))
        (secEq S.join-coordinate (pull 5 T.hopf (fst (fst (suspensionEquiv 3 G)) a)))
      ∙ cong (λ b → pull 5 (Iso.fun model) (pull 5 T.hopf b)) (suspensionEquiv-formula 3 G a)
      ∙ pull-comp 5 (Iso.fun model) T.hopf (suspend-class 4 a)

    product-up : (a : H 4 (typ G))
      → suspend-class 4 (pull 4 PO.inr (S.reduced a))
        ≡ pull 5 raw-product (suspend-class 4 a)
    product-up a = sym (suspend-pull 4 PO.inr (S.reduced a))
      ∙ cong (pull 5 (suspFun PO.inr)) (up-reduced a)
      ∙ pull-comp 5 (suspFun PO.inr) raw (suspend-class 4 a)

    encode : EM ℤ/2 4 → 0ₖ {G = ℤ/2} 5 ≡ 0ₖ 5
    encode = EM→ΩEM+1 4
    _+₄_ : EM ℤ/2 4 → EM ℤ/2 4 → EM ℤ/2 4
    _+₄_ = EMG._+ₖ_

    path-value : (f : typ G → EM ℤ/2 4) (a b : typ G)
      → cong (λ z → suspend-representative 4 f (T.hopf z))
          (sym (Join.push a refl) ∙∙ Join.push a b ∙∙ sym (Join.push refl b))
        ≡ encode (f a +₄ (f (b ∙ a) +₄ f b))
    path-value f a b = cong-∙∙ (λ z → suspend-representative 4 f (T.hopf z))
        (sym (Join.push a refl)) (Join.push a b) (sym (Join.push refl b))
      ∙ cong₃ _∙∙_∙∙_
        (sym (symConst-ℤ/2 5 _ (encode (f (refl ∙ a))))
          ∙ cong (λ x → encode (f x)) (sym (lUnit a))) refl
        (sym (symConst-ℤ/2 5 _ (encode (f (b ∙ refl))))
          ∙ cong (λ x → encode (f x)) (sym (rUnit b)))
      ∙ doubleCompPath≡compPath (encode (f a)) (encode (f (b ∙ a))) (encode (f b))
      ∙ cong (encode (f a) ∙_) (sym (EM→ΩEM+1-hom 4 (f (b ∙ a)) (f b)))
      ∙ sym (EM→ΩEM+1-hom 4 (f a) (f (b ∙ a) +₄ f b))

    raw-formula : (a : H 4 (typ G))
      → pull 5 raw-product (suspend-class 4 a)
        ≡ suspend-class 4 (plus 4 (pull 4 fst a) (plus 4 (pull 4 opposite a) (pull 4 snd a)))
    raw-formula = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ where
        north → refl
        south → refl
        (merid (a , b) i) j → path-value f a b j i)

  opaque
    product-formula : (a : H 4 (typ G))
      → pull 4 PO.inr (S.reduced a)
        ≡ plus 4 (pull 4 fst a) (plus 4 (pull 4 opposite a) (pull 4 snd a))
    product-formula a = isoFunInjective (equivToIso (fst (suspensionEquiv 3 (G ×∙ G)))) _ _
      (suspensionEquiv-formula 3 (G ×∙ G) (pull 4 PO.inr (S.reduced a))
        ∙ product-up a ∙ raw-formula a
        ∙ sym (suspensionEquiv-formula 3 (G ×∙ G)
          (plus 4 (pull 4 fst a) (plus 4 (pull 4 opposite a) (pull 4 snd a)))))
