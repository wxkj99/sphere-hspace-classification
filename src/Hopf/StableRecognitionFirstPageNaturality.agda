{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionFirstPageNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Group.Base using (π; πHom)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM-pres+ₖ)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionFirstPageOrdinary as Ordinary
import Hopf.StableRecognitionSectionLayerNaturality as Sections
import Hopf.StableRecognitionLocalTrivializationNaturality as Trivialization

-- Contravariant cohomology transport along a path of types is precisely
-- pullback by transport in the original family.  The displayed map is
-- needed when the base map preserves the basepoint by a nontrivial path.
coefficient-transport : (q : ℕ) {A B : Type} (p : A ≡ B) (x : E.coHom q ℤ/2 B)
  → fst (Trivialization.transport-hom
      (sym (cong (λ X → E.coHomGr q ℤ/2 X) p))) x
    ≡ E.coHomFun {G = ℤ/2} q (transport p) x
coefficient-transport q {A} = J
  (λ B p → (x : E.coHom q ℤ/2 B) →
    fst (Trivialization.transport-hom
      (sym (cong (λ X → E.coHomGr q ℤ/2 X) p))) x
      ≡ E.coHomFun {G = ℤ/2} q (transport p) x)
  (λ x → substRefl {B = λ (G : AbGroup ℓ-zero) → fst G}
      {x = E.coHomGr q ℤ/2 A} x
    ∙ sym (ST.elim
      {B = λ x → E.coHomFun {G = ℤ/2} q (transport refl) x ≡ x}
      (λ _ → ST.isSetPathImplicit)
      (λ f → cong ST.∣_∣₂ (funExt λ a → cong f (transportRefl a))) x))

cohomology-compose : (q : ℕ) {A B C : Type} (f : A → B) (g : B → C)
  (x : E.coHom q ℤ/2 C)
  → E.coHomFun {G = ℤ/2} q f (E.coHomFun {G = ℤ/2} q g x)
    ≡ E.coHomFun {G = ℤ/2} q (λ a → g (f a)) x
cohomology-compose q f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module BasedFamilyMap (B B' : Pointed₀) (F : typ B → Type) (F' : typ B' → Type)
  (connected : isConnected 3 (typ B)) (connected' : isConnected 3 (typ B'))
  (base : B' →∙ B) (on-fiber : (b : typ B') → F' b → F (fst base b))
  (j p q : ℕ) where
  module S = Ordinary.At B F connected j p q
  module T = Ordinary.At B' F' connected' j p q
  module N = Sections.FirstPageMap (typ B) (typ B') F F' (fst base) on-fiber j p q
  module C = Trivialization.BasedMap B B' connected connected'
    S.P.L.Coefficient T.P.L.Coefficient base
    (λ b → E.coHomHom {G = ℤ/2} q (on-fiber b))

  source-coefficient target-coefficient : AbGroup ℓ-zero
  source-coefficient = E.coHomGr q ℤ/2 (F (pt B))
  target-coefficient = E.coHomGr q ℤ/2 (F' (pt B'))

  base-fiber-map : F' (pt B') → F (pt B)
  base-fiber-map x = transport (cong F (snd base)) (on-fiber (pt B') x)

  coefficient-is-base-fiber : (x : E.coHom q ℤ/2 (F (pt B)))
    → fst C.coefficient-hom x ≡ E.coHomFun {G = ℤ/2} q base-fiber-map x
  coefficient-is-base-fiber x =
    cong (E.coHomFun {G = ℤ/2} q (on-fiber (pt B')))
      (coefficient-transport q (cong F (snd base)) x)
    ∙ cohomology-compose q (on-fiber (pt B')) (transport (cong F (snd base))) x

  ordinary-cochains : (typ B → EM source-coefficient p)
    → typ B' → EM target-coefficient p
  ordinary-cochains f b = inducedFun-EM
    {G' = source-coefficient} {H' = target-coefficient} C.coefficient-hom p (f (fst base b))

  ordinary-map : AbGroupHom (E.coHomGr p source-coefficient (typ B))
    (E.coHomGr p target-coefficient (typ B'))
  fst ordinary-map = ST.map ordinary-cochains
  snd ordinary-map = makeIsGroupHom
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ f g →
      cong ST.∣_∣₂ (funExt λ b → inducedFun-EM-pres+ₖ
        {G' = source-coefficient} {H' = target-coefficient}
        C.coefficient-hom p (f (fst base b)) (g (fst base b)))))

  trivialization-natural : (x : S.P.LocalCohomology)
    → Iso.fun (fst (T.T.cohomology p)) (fst (N.N.Coefficient.cohomology p) x)
      ≡ fst ordinary-map (Iso.fun (fst (S.T.cohomology p)) x)
  trivialization-natural = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt λ b → C.EM-square b p (f (fst base b))))

  -- This is the square for the root module's actual ordinary first-page
  -- GroupIso and the actual section-fiber map, not an independently
  -- selected map on an abstract page with isomorphic coefficient types.
  first-page-natural : (x : π (suc (suc j)) S.P.L.ActualLayer)
    → Iso.fun (fst T.actual-first-page) (fst (πHom (suc j) N.N.layer-map) x)
      ≡ fst ordinary-map (Iso.fun (fst S.actual-first-page) x)
  first-page-natural x = cong (Iso.fun (fst (T.T.cohomology p)))
      (N.first-page-natural x)
    ∙ trivialization-natural (Iso.fun (fst S.P.actual-first-page-group) x)
