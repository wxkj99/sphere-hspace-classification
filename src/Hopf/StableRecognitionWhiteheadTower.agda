{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadTower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt; _→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethConnectivity as Connectivity

-- Level a is the classical (a-1)-connected cover.  Cubical truncations
-- are indexed by h-level, so the actual truncation level is suc a.
-- Level zero is canonically equivalent to Y; it is not identified with
-- Y by changing the definitions of the later structure maps.
module At (Y : Pointed₀) where
  Space : ℕ → Type
  Space a = Connectivity.Cover.Space (suc a) Y

  point : (a : ℕ) → Space a
  point a = pt Y , refl

  space∙ : ℕ → Pointed₀
  space∙ a = Space a , point a

  projection : (a : ℕ) → space∙ a →∙ Y
  projection a = fst , refl

  connected : (a : ℕ) → isConnected (suc a) (Space a)
  connected a = Connectivity.Cover.connected (suc a) Y

  lower-trunc : (a : ℕ) → Tr.∥ typ Y ∥ (suc (suc a)) → Tr.∥ typ Y ∥ (suc a)
  lower-trunc a = Tr.rec
    (isOfHLevelSuc (suc a) (Tr.isOfHLevelTrunc (suc a))) Tr.∣_∣ₕ

  lower-trunc-unit : (a : ℕ) (y : typ Y)
    → lower-trunc a (Tr.∣ y ∣ₕ) ≡ Tr.∣ y ∣ₕ
  lower-trunc-unit a y = refl

  transition : (a : ℕ) → Space (suc a) → Space a
  transition a (y , p) = y , cong (lower-trunc a) p

  transition∙ : (a : ℕ) → space∙ (suc a) →∙ space∙ a
  transition∙ a = transition a , refl

  transition-projects : (a : ℕ) (z : Space (suc a))
    → fst (transition a z) ≡ fst z
  transition-projects a z = refl

  initialIso : Iso (Space zero) (typ Y)
  Iso.fun initialIso = fst
  Iso.inv initialIso y = y , Tr.isOfHLevelTrunc 1 (Tr.∣ y ∣ₕ) (Tr.∣ pt Y ∣ₕ)
  Iso.sec initialIso y = refl
  Iso.ret initialIso (y , p) i = y ,
    isProp→isSet (Tr.isOfHLevelTrunc 1) (Tr.∣ y ∣ₕ) (Tr.∣ pt Y ∣ₕ)
      (Tr.isOfHLevelTrunc 1 (Tr.∣ y ∣ₕ) (Tr.∣ pt Y ∣ₕ)) p i

  initial : Space zero ≃ typ Y
  initial = isoToEquiv initialIso

  -- A classical M-type has h-level M+2.  Its (M+1)-st cover is the
  -- actual fiber of an equivalence, hence contractible.
  terminal : (M : ℕ) → isOfHLevel (suc (suc M)) (typ Y)
    → isContr (Space (suc M))
  terminal M truncated = equiv-proof
    (isoToIsEquiv (invIso (Tr.truncIdempotentIso (suc (suc M)) truncated)))
    (Tr.∣ pt Y ∣ₕ)

-- Precomposition of the actual unpointed EM mapping types preserves
-- their zero maps definitionally.  It therefore induces an actual
-- map of the cover towers, with the square below fixed explicitly.
module Precompose (A B : Type) (f : B → A) (M : ℕ) where
  K : Type
  K = EM ℤ/2 M

  source : Pointed₀
  source = (A → K) , (λ _ → 0ₖ {G = ℤ/2} M)

  target : Pointed₀
  target = (B → K) , (λ _ → 0ₖ {G = ℤ/2} M)

  module S = At source
  module T = At target

  precompose : (A → K) → B → K
  precompose g b = g (f b)

  map : (a : ℕ) → S.Space a → T.Space a
  map a (g , p) = precompose g , cong (Tr.map {n = suc a} precompose) p

  map∙ : (a : ℕ) → S.space∙ a →∙ T.space∙ a
  map∙ a = map a , refl

  projects : (a : ℕ) (z : S.Space a)
    → fst (map a z) ≡ precompose (fst z)
  projects a z = refl

  private
    lower-trunc-natural : (a : ℕ) (z : Tr.∥ (A → K) ∥ (suc (suc a)))
      → T.lower-trunc a (Tr.map precompose z)
        ≡ Tr.map precompose (S.lower-trunc a z)
    lower-trunc-natural a = Tr.elim
      (λ _ → isOfHLevelPath (suc (suc a))
        (isOfHLevelSuc (suc a) (Tr.isOfHLevelTrunc (suc a))) _ _)
      (λ _ → refl)

  transition-natural : (a : ℕ) (z : S.Space (suc a))
    → T.transition a (map (suc a) z) ≡ map a (S.transition a z)
  transition-natural a (g , p) i = precompose g ,
    (λ j → lower-trunc-natural a (p j) i)

-- The finite geometric object needed for Serre is the sections of
-- these covers.  No pages, differentials or multiplication are assumed.
module Sections (B : Type) (F : B → Type) (M : ℕ) where
  K : Type
  K = EM ℤ/2 M

  mapping : B → Pointed₀
  mapping b = (F b → K) , (λ _ → 0ₖ {G = ℤ/2} M)

  Stage : ℕ → Type
  Stage a = (b : B) → At.Space (mapping b) a

  point : (a : ℕ) → Stage a
  point a b = At.point (mapping b) a

  transition : (a : ℕ) → Stage (suc a) → Stage a
  transition a s b = At.transition (mapping b) a (s b)

  total-map : (a : ℕ) → Stage a → (Σ B F → K)
  total-map a s (b , x) = fst (s b) x

  transition-projects : (a : ℕ) (s : Stage (suc a))
    → total-map a (transition a s) ≡ total-map (suc a) s
  transition-projects a s = refl

  initialIso : Iso (Stage zero) (Σ B F → K)
  Iso.fun initialIso = total-map zero
  Iso.inv initialIso g b = Iso.inv (At.initialIso (mapping b)) (λ x → g (b , x))
  Iso.sec initialIso g = refl
  Iso.ret initialIso s i b = Iso.ret (At.initialIso (mapping b)) (s b) i

  initial : Stage zero ≃ (Σ B F → K)
  initial = isoToEquiv initialIso

  terminal : isContr (Stage (suc M))
  terminal = isOfHLevelΠ 0 λ b → At.terminal (mapping b) M
    (isOfHLevelΠ (suc (suc M)) (λ _ → hLevelEM ℤ/2 M))

-- A map of actual type families induces a contravariant map of the
-- finite towers.  On the zero end it is literally precomposition by
-- the specified total-space map.
module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (M : ℕ) where
  module S = Sections B F M
  module T = Sections B' F' M

  total : Σ B' F' → Σ B F
  total (b , x) = base b , on-fiber b x

  pull : (a : ℕ) → S.Stage a → T.Stage a
  pull a s b = Precompose.map (F (base b)) (F' b) (on-fiber b) M a (s (base b))

  transition-natural : (a : ℕ) (s : S.Stage (suc a))
    → T.transition a (pull (suc a) s) ≡ pull a (S.transition a s)
  transition-natural a s i b =
    Precompose.transition-natural (F (base b)) (F' b) (on-fiber b) M a (s (base b)) i

  total-map-natural : (a : ℕ) (s : S.Stage a)
    → T.total-map a (pull a s) ≡ (λ x → S.total-map a s (total x))
  total-map-natural a s = refl

  initial-natural : (s : S.Stage zero)
    → fst T.initial (pull zero s) ≡ (λ x → fst S.initial s (total x))
  initial-natural s = refl
