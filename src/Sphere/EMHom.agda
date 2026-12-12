{-# OPTIONS --safe --lossy-unification #-}
module Sphere.EMHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.WhiteheadsLemma using (PathPΩ^→Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base as EM
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (emloop; elimSet)
open import Cubical.HITs.Susp
import Cubical.HITs.Truncation as TR
import Cubical.HITs.SetTruncation as ST
open ST using (∥_∥₂; ∣_∣₂; squash₂)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Sphere.EMDetect

private
  variable ℓ : Level

-- πGr m is the homotopy group in degree suc m.
π-zero : (m : ℕ) {X Y : Pointed ℓ} → (X →∙ Y) → Type ℓ
π-zero m {X = X} {Y = Y} f =
  (x : fst (πGr m X)) → fst (πHom m f) x ≡ 1π (suc m)

opaque
  -- Conjugating a loop by the chosen basepoint path gives precisely
  -- the square needed by the dependent EM₁ eliminator.
  loop-null-square : {X Y : Pointed ℓ} (f : X →∙ Y)
    (p : pt X ≡ pt X) → fst (Ω→ f) p ≡ refl
    → PathP (λ i → fst f (p i) ≡ pt Y) (snd f) (snd f)
  loop-null-square {X = X} {Y = Y} =
    →∙J (λ y f → (p : pt X ≡ pt X) → fst (Ω→ f) p ≡ refl
      → PathP (λ i → fst f (p i) ≡ y) (snd f) (snd f))
      (λ f p q i j → (rUnit (cong f p) ∙ q) j i)

  EM₁-Ω-zero→null : (G : AbGroup ℓ) (Y : Pointed ℓ)
    → isGroupoid (typ Y) → (f : EM∙ G 1 →∙ Y)
    → Ω→ f ≡ const∙ (Ω (EM∙ G 1)) (Ω Y)
    → f ≡ const∙ (EM∙ G 1) Y
  EM₁-Ω-zero→null G Y h f z = constantPointed≡ f
    (funExt (EM₁.elimSet (AbGroup→Group G)
      (λ x → h (fst f x) (pt Y)) (snd f)
      (λ g → loop-null-square f (emloop g)
        (cong (λ v → fst v (emloop g)) z))))

  -- Restriction to the raw suspension is injective into a suitably
  -- truncated target. The suspension-loop adjunction detects nullity.
  EM-suc-Ω-zero→null : (G : AbGroup ℓ) (m : ℕ) (Y : Pointed ℓ)
    → isOfHLevel (4 + m) (typ Y)
    → (f : EM∙ G (2 + m) →∙ Y)
    → Ω→ f ≡ const∙ (Ω (EM∙ G (2 + m))) (Ω Y)
    → f ≡ const∙ (EM∙ G (2 + m)) Y
  EM-suc-Ω-zero→null {ℓ = ℓ} G m Y h f z = constantPointed≡ f
    (funExt (EM.elim {G = G} (2 + m) {A = λ x → fst f x ≡ pt Y}
      (λ x → isOfHLevelSuc (3 + m) (h (fst f x) (pt Y)))
      (λ x → cong (λ v → fst v x) raw-null)))
    where
    R : Pointed ℓ
    R = EM-raw∙ G (suc m)

    r : Susp∙ (typ R) →∙ Y
    r = f ∘∙ raw-inclusion G (2 + m)

    adj-null : fromSusp→toΩ {A = R} r ≡ const∙ R (Ω Y)
    adj-null = constantPointed≡ (fromSusp→toΩ r) (funExt λ a →
      Ω→∘ f (raw-inclusion G (2 + m)) (toSusp R a)
      ∙ cong (λ v → fst v
          (fst (Ω→ (raw-inclusion G (2 + m))) (toSusp R a))) z)

    adj-const : fromSusp→toΩ {A = R} (const∙ (Susp∙ (typ R)) Y)
      ≡ const∙ R (Ω Y)
    adj-const = constantPointed≡ _ (funExt λ _ → sym (rUnit refl))

    raw-null : r ≡ const∙ (Susp∙ (typ R)) Y
    raw-null = isoInvInjective ΩSuspAdjointIso r _ (adj-null ∙ sym adj-const)

  -- Rebracketing iterated loops, including the map and its basepoint.
  Ω-null-shift : (m : ℕ) {X Y : Pointed ℓ} (f : X →∙ Y)
    → Ω^→ (suc m) f ≡ const∙ ((Ω^ (suc m)) X) ((Ω^ (suc m)) Y)
    → Ω^→ m (Ω→ f) ≡ const∙ ((Ω^ m) (Ω X)) ((Ω^ m) (Ω Y))
  Ω-null-shift m {X = X} {Y = Y} f = transport
    (λ i → Path (flipΩPath {A = X} m i →∙ flipΩPath {A = Y} m i)
      (PathPΩ^→Ω m f i)
      (const∙ (flipΩPath {A = X} m i) (flipΩPath {A = Y} m i)))

  -- The induction is stated with an arbitrary truncated target so the
  -- induction hypothesis applies directly to its loop space.
  EM-Ωⁿ-zero→null : (G : AbGroup ℓ) (m : ℕ) (Y : Pointed ℓ)
    → isOfHLevel (3 + m) (typ Y)
    → (f : EM∙ G (suc m) →∙ Y)
    → Ω^→ (suc m) f
       ≡ const∙ ((Ω^ (suc m)) (EM∙ G (suc m))) ((Ω^ (suc m)) Y)
    → f ≡ const∙ (EM∙ G (suc m)) Y
  EM-Ωⁿ-zero→null G zero Y h f z = EM₁-Ω-zero→null G Y h f z
  EM-Ωⁿ-zero→null {ℓ = ℓ} G (suc m) Y h f z =
    EM-suc-Ω-zero→null G m Y h f loop-null
    where
    e : EM∙ G (suc m) →∙ Ω (EM∙ G (2 + m))
    e = EM→ΩEM+1 {G = G} (suc m) , EM→ΩEM+1-0ₖ {G = G} (suc m)

    g : EM∙ G (suc m) →∙ Ω Y
    g = Ω→ f ∘∙ e

    g-zero : Ω^→ (suc m) g
      ≡ const∙ ((Ω^ (suc m)) (EM∙ G (suc m))) ((Ω^ (suc m)) (Ω Y))
    g-zero = Ω^→∘∙ (suc m) (Ω→ f) e
      ∙ cong (_∘∙ Ω^→ (suc m) e) (Ω-null-shift (suc m) f z)
      ∙ constantPointed≡ _ refl

    g-null : g ≡ const∙ (EM∙ G (suc m)) (Ω Y)
    g-null = EM-Ωⁿ-zero→null G m (Ω Y)
      (isOfHLevelPath' (3 + m) h (pt Y) (pt Y)) g g-zero

    loop-null : Ω→ f ≡ const∙ (Ω (EM∙ G (2 + m))) (Ω Y)
    loop-null = constantPointed≡ (Ω→ f) (funExt λ p →
      cong (fst (Ω→ f)) (sym (Iso.sec (Iso-EM-ΩEM+1 {G = G} (suc m)) p))
      ∙ cong (λ v → fst v (ΩEM+1→EM {G = G} (suc m) p)) g-null)

  set-Ωⁿ : (n : ℕ) (Y : Pointed ℓ)
    → isOfHLevel (2 + n) (typ Y) → isSet (typ ((Ω^ n) Y))
  set-Ωⁿ zero Y h = h
  set-Ωⁿ (suc n) Y h = subst (λ Z → isSet (typ Z))
    (sym (flipΩPath {A = Y} n))
    (set-Ωⁿ n (Ω Y) (isOfHLevelPath' (2 + n) h (pt Y) (pt Y)))

  π-zero→Ω-zero : (m : ℕ) {X Y : Pointed ℓ}
    → isOfHLevel (3 + m) (typ Y) → (f : X →∙ Y) → π-zero m f
    → Ω^→ (suc m) f ≡ const∙ ((Ω^ (suc m)) X) ((Ω^ (suc m)) Y)
  π-zero→Ω-zero m {Y = Y} h f z = constantPointed≡ _
    (funExt λ p → cong (ST.rec (set-Ωⁿ (suc m) Y h) (idfun _)) (z ∣ p ∣₂))

  EM-π-zero→null : (G H : AbGroup ℓ) (m : ℕ)
    → (f : EM∙ G (suc m) →∙ EM∙ H (suc m)) → π-zero m f
    → f ≡ const∙ (EM∙ G (suc m)) (EM∙ H (suc m))
  EM-π-zero→null G H m f z = EM-Ωⁿ-zero→null G m (EM∙ H (suc m))
    (hLevelEM H (suc m)) f (π-zero→Ω-zero m (hLevelEM H (suc m)) f z)

-- The induced homomorphism written in coefficient coordinates, using
-- exactly EMDetect's canonical isomorphisms in degree suc m.
EM-πHom : (G H : AbGroup ℓ) (m : ℕ)
  → (EM∙ G (suc m) →∙ EM∙ H (suc m)) → AbGroupHom G H
EM-πHom G H m f = compGroupHom
  (GroupIso→GroupHom (invGroupIso (EM-π-canonical G m)))
  (compGroupHom (πHom m f) (GroupIso→GroupHom (EM-π-canonical H m)))

opaque
  EM-πHom-zero→null : (G H : AbGroup ℓ) (m : ℕ)
    → (f : EM∙ G (suc m) →∙ EM∙ H (suc m))
    → ((g : fst G) → fst (EM-πHom G H m f) g ≡ AbGroupStr.0g (snd H))
    → f ≡ const∙ (EM∙ G (suc m)) (EM∙ H (suc m))
  EM-πHom-zero→null G H m f z = EM-π-zero→null G H m f λ x →
    isoFunInjective (fst (EM-π-canonical H m)) _ _
      (cong (Iso.fun (fst (EM-π-canonical H m)) ∘ fst (πHom m f))
          (sym (Iso.ret (fst (EM-π-canonical G m)) x))
       ∙ z (Iso.fun (fst (EM-π-canonical G m)) x)
       ∙ sym (IsGroupHom.pres1 (snd (EM-π-canonical H m))))

  EM-coHom-zero : (G A : AbGroup ℓ) (m : ℕ)
    → ((h : AbGroupHom G A) (g : fst G) → fst h g ≡ AbGroupStr.0g (snd A))
    → (x : coHom (suc m) A (EM G (suc m))) → x ≡ 0ₕ (suc m)
  EM-coHom-zero {ℓ = ℓ} G A m z x =
    isoFunInjective (equivToIso (fst e)) _ _
      (red-zero (fst (fst e) x) ∙ sym (IsGroupHom.pres1 (snd e)))
    where
    e : AbGroupEquiv (coHomGr (suc m) A (EM G (suc m)))
      (coHomRedGr (suc m) A (EM∙ G (suc m)))
    e = coHom≅coHomRed m A (EM∙ G (suc m))

    red-zero : (x : coHomRed (suc m) A (EM∙ G (suc m))) → x ≡ 0ₕ∙ (suc m)
    red-zero = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      (λ f → cong ∣_∣₂ (EM-πHom-zero→null G A m f (z (EM-πHom G A m f))))

  -- Degree d = 2 + n, with (d-1)-connected X. This is the range of
  -- EMDetect.Detection, and includes d = 4 and d = 5 (n = 2 and n = 3).
  Hⁿ-conn-zero : (n : ℕ) (X : Pointed ℓ)
    → isConnected (3 + n) (typ X) → (A : AbGroup ℓ)
    → ((h : GroupHom (πGr (suc n) X) (AbGroup→Group A))
        (g : fst (πGr (suc n) X)) → fst h g ≡ AbGroupStr.0g (snd A))
    → (x : coHom (2 + n) A (typ X)) → x ≡ 0ₕ (2 + n)
  Hⁿ-conn-zero {ℓ = ℓ} n X c A z x =
    isoFunInjective (equivToIso (fst e)) _ _
      (EM-coHom-zero (P n X) A (suc n) z (fst (fst e) x)
       ∙ sym (IsGroupHom.pres1 (snd e)))
    where
    e : AbGroupEquiv (coHomGr (2 + n) A (typ X))
      (coHomGr (2 + n) A (EM (P n X) (2 + n)))
    e = compGroupEquiv
      (invGroupEquiv (coHom-truncation A (2 + n) (typ X)))
      (coHomEquiv {G = A} (2 + n)
        (equivToIso (fst (Detection.EM≃T n X c))))
