{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionFiberNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionWhiteheadTower as Tower

π-compose : {X Y Z : Pointed₀} (n : ℕ) (g : Y →∙ Z) (f : X →∙ Y)
  (x : π (suc n) X)
  → fst (πHom n (g ∘∙ f)) x ≡ fst (πHom n g) (fst (πHom n f) x)
π-compose n g f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (Ω^→∘∙ (suc n) g f)) p))

-- A specified square in its useful normal form.  The target basepoints
-- are the images of the source basepoints, and comm a₀ is retained as
-- the target horizontal map's basepoint path.  None of u, v is assumed
-- invertible.  Tower precomposition squares have exactly this form.
module Square (A B A' B' : Type) (a₀ : A)
  (f : A → B) (g : A' → B') (u : A → A') (v : B → B')
  (comm : (a : A) → g (u a) ≡ v (f a)) where

  source-upper source-lower target-upper target-lower : Pointed₀
  source-upper = A , a₀
  source-lower = B , f a₀
  target-upper = A' , u a₀
  target-lower = B' , v (f a₀)

  source : source-upper →∙ source-lower
  source = f , refl

  target : target-upper →∙ target-lower
  target = g , comm a₀

  upper : source-upper →∙ target-upper
  upper = u , refl

  lower-map : source-lower →∙ target-lower
  lower-map = v , refl

  source-fiber : Pointed₀
  source-fiber = fiber f (f a₀) , a₀ , refl

  target-fiber : Pointed₀
  target-fiber = fiber g (v (f a₀)) , u a₀ , comm a₀

  map : typ source-fiber → typ target-fiber
  map (a , p) = u a , comm a ∙ cong v p

  pointed-map : source-fiber →∙ target-fiber
  pointed-map = map , ΣPathP (refl , sym (rUnit (comm a₀)))

  source-projection : source-fiber →∙ source-upper
  source-projection = fst , refl

  target-projection : target-fiber →∙ target-upper
  target-projection = fst , refl

  projection-square : target-projection ∘∙ pointed-map
    ≡ upper ∘∙ source-projection
  projection-square = refl

  transition-square : target ∘∙ upper ≡ lower-map ∘∙ source
  transition-square =
    ΣPathP (refl , sym (lUnit (comm a₀)))
    ∙ ΣPathP (funExt comm , (λ i j → comm a₀ (i ∨ j)))
    ∙ ΣPathP (refl , rUnit refl)

  -- The basic path-fibration connecting map, with the chosen square's
  -- basepoint path.  This is an actual pointed naturality square.
  -- Comparison with every iterated LES boundary is a separate theorem.
  source-connect : Ω source-lower →∙ source-fiber
  source-connect = (λ p → a₀ , p) , refl

  target-connect : Ω target-lower →∙ target-fiber
  target-connect = (λ p → u a₀ , comm a₀ ∙ p) ,
    ΣPathP (refl , sym (rUnit (comm a₀)))

  strict-loop-map : Ω source-lower →∙ Ω target-lower
  strict-loop-map = cong v , refl

  loop-map-normalization : Ω→ lower-map ≡ strict-loop-map
  loop-map-normalization = →∙Homogeneous≡ (isHomogeneousPath B' refl)
    (funExt λ p → sym (rUnit (cong v p)))

  connect-square : pointed-map ∘∙ source-connect
    ≡ target-connect ∘∙ Ω→ lower-map
  connect-square = cong (target-connect ∘∙_) (sym loop-map-normalization)

  module S = LES.πLES source
  module T = LES.πLES target

  include-square : (n : ℕ) (x : π (suc n) source-fiber)
    → fst (T.fib→A n) (fst (πHom n pointed-map) x)
      ≡ fst (πHom n upper) (fst (S.fib→A n) x)
  include-square n x =
    cong (λ h → h (fst (πHom n pointed-map) x))
      (cong ST.map (cong fst (LES.Ω^fibf→A≡ (suc n) target)))
    ∙ sym (π-compose n target-projection pointed-map x)
    ∙ cong (λ h → fst (πHom n h) x) projection-square
    ∙ π-compose n upper source-projection x
    ∙ cong (fst (πHom n upper))
      (sym (funExt⁻ (cong ST.map
        (cong fst (LES.Ω^fibf→A≡ (suc n) source))) x))

  descend-square : (n : ℕ) (x : π (suc n) source-upper)
    → fst (T.A→B n) (fst (πHom n upper) x)
      ≡ fst (πHom n lower-map) (fst (S.A→B n) x)
  descend-square n x = sym (π-compose n target upper x)
    ∙ cong (λ h → fst (πHom n h) x) transition-square
    ∙ π-compose n lower-map source x

module Precompose (A B : Type) (h : B → A) (M a : ℕ) where
  module P = Tower.Precompose A B h M
  module Natural = Square (P.S.Space (suc a)) (P.S.Space a)
    (P.T.Space (suc a)) (P.T.Space a) (P.S.point (suc a))
    (P.S.transition a) (P.T.transition a)
    (P.map (suc a)) (P.map a) (P.transition-natural a)
  open Natural public

module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (M a : ℕ) where
  module P = Tower.FamilyMap B B' F F' base on-fiber M
  module Natural = Square (P.S.Stage (suc a)) (P.S.Stage a)
    (P.T.Stage (suc a)) (P.T.Stage a) (P.S.point (suc a))
    (P.S.transition a) (P.T.transition a)
    (P.pull (suc a)) (P.pull a) (P.transition-natural a)
  open Natural public
