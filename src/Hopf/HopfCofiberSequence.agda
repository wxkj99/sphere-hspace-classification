{-# OPTIONS --safe --lossy-unification #-}
module Hopf.HopfCofiberSequence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.Pushout as PO
import Cubical.HITs.Join as Join
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; SmashJoinIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit using (isContr-Hⁿ⁺¹[Unit,G])
open import LW.AdemRows using (doubleH)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv; suspensionEquiv-formula)
open import Hopf.LoopingAction using (τ)
open import Hopf.LoopSuspensionEvaluation using (adj; inverse-counit)
import Hopf.TripleJoinBase as Triple

private
  zeroH : ∀ {A : Type} n → E.coHom n ℤ/2 A
  zeroH n = E.0ₕ n
  pull : ∀ {A B : Type} n → (A → B) → E.coHom n ℤ/2 B → E.coHom n ℤ/2 A
  pull = E.coHomFun {G = ℤ/2}

  cohom-iso : ∀ n {A B : Type} → Iso A B → Iso (E.coHom n ℤ/2 B) (E.coHom n ℤ/2 A)
  Iso.fun (cohom-iso n e) = pull n (Iso.fun e)
  Iso.inv (cohom-iso n e) = pull n (Iso.inv e)
  Iso.sec (cohom-iso n e) = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt λ x → cong f (Iso.ret e x)))
  Iso.ret (cohom-iso n e) = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt λ x → cong f (Iso.sec e x)))

  negative-id : ∀ {A : Type} n (a : E.coHom n ℤ/2 A) → E.-ₕ_ a ≡ a
  negative-id n a = sym (E.rUnitₕ n (E.-ₕ_ a))
    ∙ cong (E._+ₕ_ (E.-ₕ_ a)) (sym (doubleH n a))
    ∙ E.assocₕ n (E.-ₕ_ a) a a
    ∙ cong (λ x → E._+ₕ_ x a) (E.lCancelₕ n a) ∙ E.lUnitₕ n a

  zero-minus : ∀ {A : Type} n (a : E.coHom n ℤ/2 A)
    → E._-ₕ_ (zeroH n) a ≡ E.-ₕ_ a
  zero-minus n = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → E.lUnitₕ n (E.-ₕ_ ST.∣ f ∣₂))

-- These maps use the actual finite Hopf construction and its actual
-- comparison to X. Exactness is transported through named equivalences,
-- so its connecting map is fixed, including its suspension convention.
module At (X : Pointed₀) (connected : isConnected 4 (typ X)) where
  module T = Triple.Finite (typ X) (pt X)
  module C = T.Connected connected
  G = Ω X
  Smash = G ⋀ G
  JoinSpace = Join.join (typ G) (typ G)
  module M = MV ℤ/2 Unit (Susp (typ G)) JoinSpace (λ _ → tt) T.hopf

  private
    up₄ : E.coHom 4 ℤ/2 (typ G) ≃ E.coHom 5 ℤ/2 (Susp (typ G))
    up₄ = fst (suspensionEquiv 3 G)
    up₅ : E.coHom 5 ℤ/2 (typ G) ≃ E.coHom 6 ℤ/2 (Susp (typ G))
    up₅ = fst (suspensionEquiv 4 G)
    compare₆ : E.coHom 6 ℤ/2 (typ X) ≃ E.coHom 6 ℤ/2 (PO.cofib T.hopf)
    compare₆ = C.pullback 6 (1 , refl)

  join-coordinate : E.coHom 4 ℤ/2 Smash ≃ E.coHom 5 ℤ/2 JoinSpace
  join-coordinate = compEquiv (fst (suspensionEquiv 3 (G ⋀∙ G)))
    (isoToEquiv (cohom-iso 5 (invIso SmashJoinIso)))

  reduced : E.coHom 4 ℤ/2 (typ G) → E.coHom 4 ℤ/2 Smash
  reduced a = invEq join-coordinate (pull 5 T.hopf (fst up₄ a))

  δ : E.coHom 4 ℤ/2 Smash → E.coHom 6 ℤ/2 (typ X)
  δ z = invEq compare₆ (fst (M.d 5) (fst join-coordinate z))

  private
    join-zero : fst join-coordinate (zeroH 4) ≡ zeroH 5
    join-zero = cong (pull 5 (Iso.inv SmashJoinIso))
      (IsGroupHom.pres1 (snd (suspensionEquiv 3 (G ⋀∙ G))))

    inverse-zero : invEq compare₆ (zeroH 6) ≡ zeroH 6
    inverse-zero = retEq compare₆ (zeroH 6)

    unit-zero : (n : ℕ) (a : E.coHom (suc n) ℤ/2 Unit) → a ≡ zeroH (suc n)
    unit-zero n a = isContr→isProp (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n) a (zeroH (suc n))

    mv-shape : (a : E.coHom 5 ℤ/2 Unit) (b : E.coHom 5 ℤ/2 (Susp (typ G)))
      → fst (M.Δ 5) (a , b) ≡ pull 5 T.hopf b
    mv-shape a b = cong (λ u → E._-ₕ_ {n = 5} {G = ℤ/2} (pull 5 (λ _ → tt) u) (pull 5 T.hopf b))
      (unit-zero 4 a) ∙ zero-minus 5 (pull 5 T.hopf b) ∙ negative-id 5 (pull 5 T.hopf b)

    restriction : (u : E.coHom 6 ℤ/2 (typ X))
      → pull 6 PO.inr (fst compare₆ u) ≡ suspend-class 5 (τ X 5 u)
    restriction u = composition u ∙ cong (λ f → pull 6 f u) evaluation-adj ∙ inverse-counit X 5 u
      where
      evaluation-adj : T.evaluation ≡ adj X sym
      evaluation-adj = funExt λ where
        north → refl
        south → refl
        (merid p i) → refl
      composition : (u : E.coHom 6 ℤ/2 (typ X))
        → pull 6 PO.inr (fst compare₆ u) ≡ pull 6 T.evaluation u
      composition = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ f → cong ST.∣_∣₂ (funExt λ s → cong f (T.compare-base-evaluation s)))

    mv-restriction : (z : E.coHom 6 ℤ/2 (PO.cofib T.hopf))
      → fst (M.i 6) z ≡ (pull 6 PO.inl z , pull 6 PO.inr z)
    mv-restriction = ST.elim
      (λ _ → isProp→isSet (isSet× ST.squash₂ ST.squash₂ _ _)) (λ _ → refl)

  opaque
    δ-zero : δ (zeroH 4) ≡ zeroH 6
    δ-zero = cong (λ z → invEq compare₆ (fst (M.d 5) z)) join-zero
      ∙ cong (invEq compare₆) (IsGroupHom.pres1 (snd (M.d 5))) ∙ inverse-zero

  opaque
    image-reduced : (a : E.coHom 4 ℤ/2 (typ G)) → δ (reduced a) ≡ zeroH 6
    image-reduced a = cong (λ z → invEq compare₆ (fst (M.d 5) z))
      (secEq join-coordinate (pull 5 T.hopf (fst up₄ a)))
      ∙ cong (invEq compare₆) (M.Im-Δ⊂Ker-d 5 (pull 5 T.hopf (fst up₄ a))
        PT.∣ (zeroH 5 , fst up₄ a) , mv-shape (zeroH 5) (fst up₄ a) ∣₁) ∙ inverse-zero

  opaque
    kernel-δ : (z : E.coHom 4 ℤ/2 Smash) → δ z ≡ zeroH 6
      → PT.∥ Σ[ a ∈ E.coHom 4 ℤ/2 (typ G) ] (reduced a ≡ z) ∥₁
    kernel-δ z killed = PT.map choose (M.Ker-d⊂Im-Δ 5 (fst join-coordinate z)
      (sym (secEq compare₆ (fst (M.d 5) (fst join-coordinate z))) ∙ cong (fst compare₆) killed))
      where
      choose : Σ[ pair ∈ (E.coHom 5 ℤ/2 Unit × E.coHom 5 ℤ/2 (Susp (typ G))) ]
          (fst (M.Δ 5) pair ≡ fst join-coordinate z)
        → Σ[ a ∈ E.coHom 4 ℤ/2 (typ G) ] (reduced a ≡ z)
      choose ((a , b) , equation) = invEq up₄ b ,
        cong (invEq join-coordinate)
          (cong (pull 5 T.hopf) (secEq up₄ b) ∙ sym (mv-shape a b) ∙ equation)
          ∙ retEq join-coordinate z

  opaque
    kernel-suspension : (u : E.coHom 6 ℤ/2 (typ X)) → τ X 5 u ≡ zeroH 5
      → PT.∥ Σ[ z ∈ E.coHom 4 ℤ/2 Smash ] (δ z ≡ u) ∥₁
    kernel-suspension u killed = PT.map choose (M.Ker-i⊂Im-d 5 (fst compare₆ u)
      (mv-restriction (fst compare₆ u) ∙ ΣPathP
        (unit-zero 5 _ , restriction u ∙ cong (suspend-class 5) killed
          ∙ sym (suspensionEquiv-formula 4 G (zeroH 5))
          ∙ IsGroupHom.pres1 (snd (suspensionEquiv 4 G)))))
      where
      choose : Σ[ w ∈ E.coHom 5 ℤ/2 JoinSpace ] (fst (M.d 5) w ≡ fst compare₆ u)
        → Σ[ z ∈ E.coHom 4 ℤ/2 Smash ] (δ z ≡ u)
      choose (w , equation) = invEq join-coordinate w ,
        cong (λ z → invEq compare₆ (fst (M.d 5) z)) (secEq join-coordinate w)
          ∙ cong (invEq compare₆) equation ∙ retEq compare₆ u

  opaque
    image-δ : (z : E.coHom 4 ℤ/2 Smash) → τ X 5 (δ z) ≡ zeroH 5
    image-δ z = isoFunInjective (equivToIso up₅) _ _
      (suspensionEquiv-formula 4 G (τ X 5 (δ z))
        ∙ sym (restriction (δ z))
        ∙ cong (pull 6 PO.inr) (secEq compare₆ (fst (M.d 5) (fst join-coordinate z)))
        ∙ sym (cong snd (mv-restriction (fst (M.d 5) (fst join-coordinate z))))
        ∙ cong snd (M.Im-d⊂Ker-i 5 (fst (M.d 5) (fst join-coordinate z))
          PT.∣ fst join-coordinate z , refl ∣₁)
        ∙ sym (IsGroupHom.pres1 (snd (suspensionEquiv 4 G))))
