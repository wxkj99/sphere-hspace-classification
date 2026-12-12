{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelFirstPageNatural where

-- Naturality of the selected geometric E2 coordinates.  Both specified
-- ordinary coordinate maps and the actual family map are transported
-- together along the same two Nat equalities.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup using (AbGroup→Group; AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Module using (LeftModule→Group; LeftModuleHom)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedTowerMap as Maps
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionFirstPageNaturality as Natural
import Hopf.StableRecognitionBorelDerivedMap as Physical

module BasedFamilyMap (B B' : Pointed₀) (F : typ B → Type) (F' : typ B' → Type)
  (connected : isConnected 3 (typ B)) (connected' : isConnected 3 (typ B'))
  (base : B' →∙ B) (on-fiber : (b : typ B') → F' b → F (fst base b))
  (D p q : ℕ) (total : p + q ≤ guard D) where
  private
    module S = First.At B F connected D p q total
    module T = First.At B' F' connected' D p q total
    module N = Natural.BasedFamilyMap B B' F F' connected connected' base on-fiber S.j p q
    module M = Physical.FamilyMap (typ B) (typ B') F F' (fst base) on-fiber D
    module Native (height : ℕ) = Maps.FamilyMap (typ B) (typ B') F F' (fst base) on-fiber height
    SourceGroup = AbGroup→Group (E.coHomGr p (E.coHomGr q ℤ/2 (F (pt B))) (typ B))
    TargetGroup = AbGroup→Group (E.coHomGr p (E.coHomGr q ℤ/2 (F' (pt B'))) (typ B'))


  coefficient : AbGroupHom (E.coHomGr q ℤ/2 (F (pt B))) (E.coHomGr q ℤ/2 (F' (pt B')))
  coefficient = N.C.coefficient-hom

  base-fiber-map : F' (pt B') → F (pt B)
  base-fiber-map = N.base-fiber-map

  coefficient-is-base-fiber : (x : E.coHom q ℤ/2 (F (pt B)))
    → fst coefficient x ≡ E.coHomFun q base-fiber-map x
  coefficient-is-base-fiber = N.coefficient-is-base-fiber

  ordinary-map : AbGroupHom (E.coHomGr p (E.coHomGr q ℤ/2 (F (pt B))) (typ B))
    (E.coHomGr p (E.coHomGr q ℤ/2 (F' (pt B'))) (typ B'))
  ordinary-map = N.ordinary-map

  map : LeftModuleHom (S.P.page 0 p q) (T.P.page 0 p q)
  map = M.map 0 p q

  opaque
    unfolding First.At.ordinary
    source-coordinate : PathP (λ i → GroupIso
        (LeftModule→Group (Pages.Sections.E (typ B) F (S.height-position i) 0 (S.stage-position i) S.j))
        SourceGroup)
      S.O.actual-first-page S.ordinary
    source-coordinate = subst2-filler (λ height stage → GroupIso
      (LeftModule→Group (Pages.Sections.E (typ B) F height 0 stage S.j)) SourceGroup)
      S.height-position S.stage-position S.O.actual-first-page

    target-coordinate : PathP (λ i → GroupIso
        (LeftModule→Group (Pages.Sections.E (typ B') F' (S.height-position i) 0 (S.stage-position i) S.j))
        TargetGroup)
      T.O.actual-first-page T.ordinary
    target-coordinate = subst2-filler (λ height stage → GroupIso
      (LeftModule→Group (Pages.Sections.E (typ B') F' height 0 stage S.j)) TargetGroup)
      S.height-position S.stage-position T.O.actual-first-page
    first-page-natural : (v : fst (S.P.page 0 p q))
      → Iso.fun (fst T.ordinary) (fst map v)
        ≡ fst ordinary-map (Iso.fun (fst S.ordinary) v)
    first-page-natural = transport (λ i →
      (v : fst (Pages.Sections.E (typ B) F (S.height-position i) 0 (S.stage-position i) S.j))
      → Iso.fun (fst (target-coordinate i))
          (fst (Native.E-map (S.height-position i) 0 (S.stage-position i) S.j) v)
        ≡ fst ordinary-map (Iso.fun (fst (source-coordinate i)) v))
      N.first-page-natural
