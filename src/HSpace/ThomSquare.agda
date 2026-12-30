{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HSpace.ThomSquare where

open import Topology hiding (inl; inr)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Fin using (isSetFin; fzero≠fone)
open import Cubical.Data.Unit using (isContrUnit*)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; Susp∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Algebra.AbGroup.Base using (AbGroupEquiv)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sᵐ,G]Full)
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module GysinCon; module genThom)
open import Sphere.SuspCup using (SuspCupSquare-left)
import HSpaceHopfFibration as Bundle

private
  away : ∀ n m → ¬ (suc n ≡ suc m) → isProp (coHom (suc n) ℤ/2 (S₊ (suc m)))
  away n m ne = isContr→isProp (isOfHLevelRespectEquiv 0
    (invEquiv (Hⁿ[Sᵐ,G]Full ℤ/2 (suc n) m .snd (snotz , ne) .fst))
    isContrUnit*)

module At (k : ℕ) (h : HSpace (S₊∙ (suc k))) where
  open Bundle.At k h using (B; B∙; P; T; totalSphere)
  d = 2 + k

  private
    connected : isConnected 3 B
    connected = isConnectedSubtr' k 3 (sphereConnected d)
    module G = GysinCon B∙ P connected ℤ/2CommRing (suc k) (idEquiv _)
    module O = genThom B∙ (λ b → Susp∙ (P b)) connected ℤ/2CommRing d (G.Q≃ (suc k) G.eq)
    module Th = G.con (suc k) G.eq O.c O.c-id

  C : Pointed₀
  C = G.EP∙

  j : B → typ C
  j = inr

  bottom-connected : isConnectedFun (d + d) j
  bottom-connected = inrConnected (d + d) _ G.πE (isConnected→isConnectedFun _ total)
    where
    total : isConnected (d + d) T
    total = isConnectedRetractFromIso _ totalSphere
      (subst (λ r → isConnected r (S₊ (suc (suc k + suc k))))
        (sym (cong (2 +_) (+-suc k (suc k)))) (sphereConnected (suc (suc k + suc k))))

  -- Since 2+d ≤ 2d, restriction to the bottom sphere detects the Thom class.
  private
    e = G.e O.c-id

    opaque
      e-nonzero : ¬ (e ≡ 0ₕ d)
      e-nonzero bad = fzero≠fone (cong (ST.rec isSetFin (λ f → f north))
        (isoFunInjective (equivToIso (Th.ϕ-equiv 0)) (0ₕ 0) one
          (IsGroupHom.pres1 (Th.ϕHom 0 .snd) ∙ sym (isoFunInjective cut (Th.ϕ 0 one) (0ₕ∙ d)
            (1ₕ-⌣ {G'' = ℤ/2Ring} d e ∙ bad)))))
        where
        one : coHom 0 ℤ/2 B
        one = 1ₕ {G'' = ℤ/2Ring}
        cut : Iso (coHomRed d ℤ/2 C) (coHom d ℤ/2 B)
        cut = compIso (invIso (equivToIso (coHom≅coHomRed (suc k) ℤ/2 C .fst)))
          (ST.setTruncIso (elim.isIsoPrecompose j (2 + d) (λ _ → EM ℤ/2 d , hLevelEM ℤ/2 d)
            (isConnectedFun≤ (2 + d) (d + d) j (suc-≤-suc (suc-≤-suc ≤SumRight)) bottom-connected)))

    thom : (i : ℕ) → AbGroupEquiv (coHomGr (suc i) ℤ/2 B) (coHomGr (suc i +' d) ℤ/2 (typ C))
    thom i = compGroupEquiv (Th.ϕGrEquiv (suc i))
      (invGroupEquiv (coHom≅coHomRed (suc (i + suc k)) ℤ/2 C))

  opaque
    off : (v : ℕ) → 0 < v → ¬ (v ≡ d) → (x : coHom (d + v) ℤ/2 (typ C)) → x ≡ 0ₕ (d + v)
    off zero pos _ = Empty.rec (¬-<-zero pos)
    off (suc i) _ ne x = subst (λ n → isProp (coHom n ℤ/2 (typ C)))
      (+'≡+ (suc i) d ∙ +-comm (suc i) d)
      (isOfHLevelRespectEquiv 1 (thom i .fst) (away i (suc k) ne)) x (0ₕ (d + suc i))

  -- The fibrewise identity c² = c(south) ⌣ c gives t² = Thom(e).
  private
    top = d +' d
    u : G.FP∙ →∙ EM∙ ℤ/2 d
    u = Iso.inv (G.mapIso (isHomogeneousEM d)) O.c

    u² : G.FP∙ →∙ EM∙ ℤ/2 top
    u² .fst x = _⌣ₖ_ {G'' = ℤ/2Ring} {n = d} {m = d} (u .fst x) (u .fst x)
    u² .snd = cong₂ (_⌣ₖ_ {G'' = ℤ/2Ring} {n = d} {m = d}) (u .snd) (u .snd)
      ∙ 0ₖ-⌣ₖ {G'' = ℤ/2Ring} d d (0ₖ d)

  representative : C →∙ EM∙ ℤ/2 d
  representative = u ∘∙ ≃∙map G.EP∙≃FP∙

  t : coHom d ℤ/2 (typ C)
  t = ST.∣ fst representative ∣₂

  bottom-nonzero : ¬ (ST.map (λ f x → f (j x)) t ≡ 0ₕ d)
  bottom-nonzero = e-nonzero

  opaque
    square-nonzero : ¬ (_⌣_ {G'' = ℤ/2Ring} {n = d} {m = d} t t ≡ 0ₕ top)
    square-nonzero vanishes = e-nonzero
      (isoFunInjective (equivToIso (thom (suc k) .fst)) e (0ₕ d)
        (cong ST.∣_∣₂ (funExt λ x → cong (λ (f : G.FP∙ →∙ EM∙ ℤ/2 top) → fst f (G.EP→FP x)) (sym square))
         ∙ vanishes ∙ sym (IsGroupHom.pres1 (thom (suc k) .snd))))
      where
      maps : Iso (G.FP∙ →∙ EM∙ ℤ/2 top) ((b : B) → Susp∙ (P b) →∙ EM∙ ℤ/2 top)
      maps = G.mapIso (isHomogeneousEM {G = ℤ/2} top)
      square : u² ≡ Iso.inv maps (λ b → O.g d b (O.c b .fst south))
      square = isoFunInjective maps u² (Iso.inv maps (λ b → O.g d b (O.c b .fst south)))
        (funExt λ b → →∙Homogeneous≡ (isHomogeneousEM top)
          (funExt (SuspCupSquare-left ℤ/2Ring d (O.c b .fst) (O.c b .snd))))
