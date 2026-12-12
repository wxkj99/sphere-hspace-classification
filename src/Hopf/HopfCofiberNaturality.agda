{-# OPTIONS --safe --lossy-unification #-}
module Hopf.HopfCofiberNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Nat.Order
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; suspFun)
import Cubical.HITs.Pushout as PO
import Cubical.HITs.Join as Join
open import Cubical.HITs.SmashProduct.Base using
  (_⋀_; _⋀∙_; _⋀→_; SmashJoinIso; Join→SuspSmash; SuspFun-Join→SuspSmash≡)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv-formula)
open import Hopf.LoopingAction using (τ; τ-pull)
import Hopf.TripleJoinBase as Triple
import Hopf.HopfCofiberSequence as Sequence

private
  H : ℕ → Type → Type
  H n = E.coHom n ℤ/2
  pull : ∀ {A B : Type} n → (A → B) → H n B → H n A
  pull = E.coHomFun {G = ℤ/2}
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

-- Naturality needed for the normalization takes values in K(F₂,3).
-- Its basepoint is the actual value of f at the source basepoint. This
-- keeps the loop map literally cong f and avoids auxiliary whiskering.
module At (X : Pointed₀) (connected : isConnected 4 (typ X))
  (f : typ X → EM ℤ/2 3) where
  Y : Pointed₀
  Y = EM ℤ/2 3 , f (pt X)
  module TX = Triple.Finite (typ X) (pt X)
  module TY = Triple.Finite (typ Y) (pt Y)
  module SX = Sequence.At X connected
  module SY = Sequence.At Y (isConnectedEM {G' = ℤ/2} 3)
  GX = Ω X
  GY = Ω Y

  loop-map : typ GX → typ GY
  loop-map = cong f
  loop-map∙ : GX →∙ GY
  loop-map∙ = loop-map , refl
  join-map : Join.join (typ GX) (typ GX) → Join.join (typ GY) (typ GY)
  join-map = Join.join→ loop-map loop-map
  smash-map : GX ⋀ GX → GY ⋀ GY
  smash-map = loop-map∙ ⋀→ loop-map∙

  private
    hopf-natural : (z : Join.join (typ GX) (typ GX))
      → suspFun loop-map (TX.hopf z) ≡ TY.hopf (join-map z)
    hopf-natural (Join.inl x) = refl
    hopf-natural (Join.inr x) = refl
    hopf-natural (Join.push b a i) j = merid (cong-∙ f a b j) i

  cofiber-map : PO.cofib TX.hopf → PO.cofib TY.hopf
  cofiber-map (PO.inl _) = PO.inl tt
  cofiber-map (PO.inr s) = PO.inr (suspFun loop-map s)
  cofiber-map (PO.push z i) = (PO.push (join-map z) ∙ cong PO.inr (sym (hopf-natural z))) i

  private
    inclusion-connected : isConnectedFun 6 (PO.inr {f = λ _ → tt} {g = TX.hopf})
    inclusion-connected = inrConnected 6 (λ _ → tt) TX.hopf
      (isConnected→isConnectedFun 6 (Triple.join-connected 3 3
        (isConnectedPath 3 connected (pt X) (pt X))
        (isConnectedPath 3 connected (pt X) (pt X))))

    evaluation-natural : (s : Susp (typ GX))
      → TY.evaluation (suspFun loop-map s) ≡ f (TX.evaluation s)
    evaluation-natural north = refl
    evaluation-natural south = refl
    evaluation-natural (merid p i) = refl

  opaque
    comparison-natural : (z : PO.cofib TX.hopf)
      → TY.compare (cofiber-map z) ≡ f (TX.compare z)
    comparison-natural = Iso.inv
      (elim.isIsoPrecompose PO.inr 4
        (λ z → (TY.compare (cofiber-map z) ≡ f (TX.compare z)) ,
          isOfHLevelPath' 4 (hLevelEM ℤ/2 3) _ _)
        (isConnectedFun≤ 4 6 PO.inr (2 , refl) inclusion-connected))
      (λ s → TY.compare-base-evaluation (suspFun loop-map s)
        ∙ evaluation-natural s ∙ cong f (sym (TX.compare-base-evaluation s)))

  private
    coordinate-X : (z : H 4 (GX ⋀ GX))
      → fst SX.join-coordinate z ≡ pull 5 (Join→SuspSmash {A = GX} {B = GX}) (suspend-class 4 z)
    coordinate-X z = cong (pull 5 Join→SuspSmash) (suspensionEquiv-formula 3 (GX ⋀∙ GX) z)
    coordinate-Y : (z : H 4 (GY ⋀ GY))
      → fst SY.join-coordinate z ≡ pull 5 (Join→SuspSmash {A = GY} {B = GY}) (suspend-class 4 z)
    coordinate-Y z = cong (pull 5 Join→SuspSmash) (suspensionEquiv-formula 3 (GY ⋀∙ GY) z)

    join-natural : (z : H 4 (GY ⋀ GY))
      → pull 5 join-map (fst SY.join-coordinate z) ≡ fst SX.join-coordinate (pull 4 smash-map z)
    join-natural z = cong (pull 5 join-map) (coordinate-Y z)
      ∙ pull-comp 5 join-map Join→SuspSmash (suspend-class 4 z)
      ∙ cong (λ g → pull 5 g (suspend-class 4 z)) (funExt (SuspFun-Join→SuspSmash≡ loop-map∙ loop-map∙))
      ∙ sym (pull-comp 5 Join→SuspSmash (suspFun smash-map) (suspend-class 4 z))
      ∙ cong (pull 5 Join→SuspSmash) (suspend-pull 4 smash-map z)
      ∙ sym (coordinate-X (pull 4 smash-map z))

    boundary-natural : (v : H 5 (Join.join (typ GY) (typ GY)))
      → pull 6 cofiber-map (fst (SY.M.d 5) v) ≡ fst (SX.M.d 5) (pull 5 join-map v)
    boundary-natural = ST.elim (λ _ → ST.isSetPathImplicit) λ h →
      cong ST.∣_∣₂ (funExt λ where
        (PO.inl _) → refl
        (PO.inr s) → refl
        (PO.push z i) j → (cong-∙ (SY.M.d-pre 5 h) (PO.push (join-map z))
          (cong PO.inr (sym (hopf-natural z))) ∙ sym (rUnit _)) j i)

    source-equiv : H 6 (typ X) ≃ H 6 (PO.cofib TX.hopf)
    source-equiv = SX.C.pullback 6 (1 , refl)
    target-equiv : H 6 (typ Y) ≃ H 6 (PO.cofib TY.hopf)
    target-equiv = SY.C.pullback 6 (1 , refl)

  opaque
    δ-natural : (z : H 4 (GY ⋀ GY))
      → pull 6 f (SY.δ z) ≡ SX.δ (pull 4 smash-map z)
    δ-natural z = isoFunInjective (equivToIso source-equiv) _ _
      (pull-comp 6 TX.compare f (SY.δ z)
        ∙ cong (λ g → pull 6 g (SY.δ z)) (sym (funExt comparison-natural))
        ∙ sym (pull-comp 6 cofiber-map TY.compare (SY.δ z))
        ∙ cong (pull 6 cofiber-map) (secEq target-equiv (fst (SY.M.d 5) (fst SY.join-coordinate z)))
        ∙ boundary-natural (fst SY.join-coordinate z)
        ∙ cong (fst (SX.M.d 5)) (join-natural z)
        ∙ sym (secEq source-equiv (fst (SX.M.d 5) (fst SX.join-coordinate (pull 4 smash-map z)))))

    loop-natural : (n : ℕ) (a : H (suc n) (typ Y))
      → τ X n (pull (suc n) f a) ≡ pull n loop-map (τ Y n a)
    loop-natural n a = τ-pull (f , refl) n a
      ∙ cong (λ g → pull n g (τ Y n a))
        (funExt λ p → sym (λ i → doubleCompPath-filler refl (cong f p) refl i))
