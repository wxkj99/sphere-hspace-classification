{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.AssocFromEta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
  using (Pointed; Pointed₀; typ; pt; _→∙_; _∘∙_; const∙; ≃∙map; ua∙)
open import Cubical.Foundations.Pointed.Homogeneous
  using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp
  using (Susp∙; north; south; merid; suspFun∙; ·Susp; Ω∘∙σ-comp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; ∙Π)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
  using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupStr)

open import Obstruction.TripleHopf using (X; homX)
open import Obstruction.SphereRepresentative
  using (e₃; alpha₆∙; HopfCube₉₆∙; representative₉∙; alpha₆-HopfCube₉₆;
         Representative₉Null; representative₉-null→TotalAssoc)
open import Obstruction.TwoTorsionReduction using (c; obstructionTwoTorsion)
open import Reduction.Associativity using (TotalAssoc)
open import Sphere.Assembly using (πAb; G; twelve-annihilates; module Multiples)
open import Sphere.EMDetect using (ℕ-multiple; hom-multiple)

-- Ordinary (unreduced) suspension of the underlying map, pointed at north.
-- In particular, south maps to south, and merid a maps to merid (fst z a).
-- This is the suspension operation used in (★), not the south-collapsing
-- representative called suspMap in Homotopy.Group.SuspensionMap.
Σ₈₅ : (S₊∙ 8 →∙ S₊∙ 5) → (S₊∙ 9 →∙ S₊∙ 6)
Σ₈₅ z = suspFun∙ (fst z)

-- π'Gr n denotes π_{n+1}. These three groups are respectively
-- π₆(S³), π₉(S³), and π₉(S⁶); πAb n has underlying group π'Gr (suc n).
P₆ P₉ Q₉ : AbGroup ℓ-zero
P₆ = G
P₉ = πAb 7 (S₊∙ 3)
Q₉ = πAb 7 (S₊∙ 6)

α : fst P₆
α = ST.∣ alpha₆∙ ∣₂

ρ : fst P₉
ρ = ST.∣ representative₉∙ ∣₂

-- (★) is merely the existence of a pointed z whose ordinary suspension
-- has fourfold sum equal to the class of the actual triple Hopf smash.
-- ℕ-multiple uses 0·x = 0 and (suc k)·x = x + k·x.
Eta3Divisible : Type
Eta3Divisible = PT.∥ Σ[ z ∈ (S₊∙ 8 →∙ S₊∙ 5) ]
  ST.∣ HopfCube₉₆∙ ∣₂ ≡ ℕ-multiple Q₉ 4 ST.∣ Σ₈₅ z ∣₂ ∥₁

-- L-b in binary form: the co-H sum is natural under a suspension.
-- Ω∘∙σ-comp is the library's meridian naturality square, including the
-- basepoint path of z. Suspension induction then gives the pointed path.
opaque
  suspension-precompose-add : ∀ {ℓA ℓB ℓC}
    (A : Pointed ℓA) (B : Pointed ℓB) (C : Pointed ℓC)
    (z : A →∙ B) (f g : Susp∙ (typ B) →∙ C)
    → (·Susp B f g ∘∙ suspFun∙ (fst z))
      ≡ ·Susp A (f ∘∙ suspFun∙ (fst z)) (g ∘∙ suspFun∙ (fst z))
  suspension-precompose-add A B C z f g = ΣPathP
    ((funExt λ { north → refl
               ; south → refl
               ; (merid a i) j → cong₂ _∙_
                   (cong (λ h → fst h a) (Ω∘∙σ-comp f z))
                   (cong (λ h → fst h a) (Ω∘∙σ-comp g z)) j i })
      , sym (lUnit refl))

-- Set-truncating the binary lemma supplies L-b for every natural-number
-- multiple. Taking f = g = id gives its degree-map formulation.
suspension-precompose : (C : Pointed₀) (z : S₊∙ 8 →∙ S₊∙ 5)
  → GroupHom (π'Gr 5 C) (π'Gr 8 C)
fst (suspension-precompose C z) = ST.map (_∘∙ Σ₈₅ z)
snd (suspension-precompose C z) = makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) λ f g →
    cong ST.∣_∣₂ (suspension-precompose-add (S₊∙ 8) (S₊∙ 5) C z f g))

opaque
  sphere3-homogeneous : isHomogeneous (S₊∙ 3)
  sphere3-homogeneous = subst isHomogeneous (ua∙ (fst e₃) (snd e₃)) homX

  representative-factorization : alpha₆∙ ∘∙ HopfCube₉₆∙ ≡ representative₉∙
  representative-factorization = →∙Homogeneous≡ sphere3-homogeneous
    (funExt alpha₆-HopfCube₉₆)

  -- e₉ has already been used in the definition of c's representative F∙.
  -- Postcomposition by e₃ therefore sends c to ρ definitionally.
  representative-coordinate : fst (π'∘∙Hom 8 (≃∙map e₃)) c ≡ ρ
  representative-coordinate = refl

  representative-two-torsion : AbGroupStr._+_ (snd P₉) ρ ρ ≡ AbGroupStr.0g (snd P₉)
  representative-two-torsion =
    sym (IsGroupHom.pres· (snd Φ) c c)
      ∙ cong (fst Φ) obstructionTwoTorsion
      ∙ IsGroupHom.pres1 (snd Φ)
    where
    Φ : GroupHom (π'Gr 8 X) (π'Gr 8 (S₊∙ 3))
    Φ = π'∘∙Hom 8 (≃∙map e₃)

-- L-a is π'∘∙Hom. L-b is suspension-precompose. Instead of choosing
-- degree representatives, we use these two homomorphisms on classes:
--   ρ = α_*(4[Σz]) = 4[α ∘ Σz] = (Σz)^*(4α).
-- Consequently 3ρ = (Σz)^*(3(4α)) = (Σz)^*(12α) = 0.
opaque
  representative-fourfold : (z : S₊∙ 8 →∙ S₊∙ 5)
    → ST.∣ HopfCube₉₆∙ ∣₂ ≡ ℕ-multiple Q₉ 4 ST.∣ Σ₈₅ z ∣₂
    → ρ ≡ fst (suspension-precompose (S₊∙ 3) z) (ℕ-multiple P₆ 4 α)
  representative-fourfold z star =
    sym (cong ST.∣_∣₂ representative-factorization)
      ∙ cong (fst post) star
      ∙ hom-multiple {A = Q₉} {B = P₉} post 4 ST.∣ Σ₈₅ z ∣₂
      ∙ sym (hom-multiple {A = P₆} {B = P₉} pre 4 α)
    where
    post : GroupHom (π'Gr 8 (S₊∙ 6)) (π'Gr 8 (S₊∙ 3))
    post = π'∘∙Hom 8 alpha₆∙
    pre : GroupHom (π'Gr 5 (S₊∙ 3)) (π'Gr 8 (S₊∙ 3))
    pre = suspension-precompose (S₊∙ 3) z

  representative-three-torsion : (z : S₊∙ 8 →∙ S₊∙ 5)
    → ST.∣ HopfCube₉₆∙ ∣₂ ≡ ℕ-multiple Q₉ 4 ST.∣ Σ₈₅ z ∣₂
    → ℕ-multiple P₉ 3 ρ ≡ AbGroupStr.0g (snd P₉)
  representative-three-torsion z star =
    cong (ℕ-multiple P₉ 3) (representative-fourfold z star)
      ∙ sym (hom-multiple {A = P₆} {B = P₉} pre 3 (ℕ-multiple P₆ 4 α))
      ∙ cong (fst pre) (sym (Multiples.mul-compose P₆ 3 4 α) ∙ twelve-annihilates α)
      ∙ IsGroupHom.pres1 (snd pre)
    where
    pre : GroupHom (π'Gr 5 (S₊∙ 3)) (π'Gr 8 (S₊∙ 3))
    pre = suspension-precompose (S₊∙ 3) z

  two-and-three-zero : (A : AbGroup ℓ-zero) (x : fst A)
    → AbGroupStr._+_ (snd A) x x ≡ AbGroupStr.0g (snd A)
    → ℕ-multiple A 3 x ≡ AbGroupStr.0g (snd A)
    → x ≡ AbGroupStr.0g (snd A)
  two-and-three-zero A x two three =
    sym (AbGroupStr.+IdR (snd A) x)
      ∙ cong (AbGroupStr._+_ (snd A) x) (sym double)
      ∙ three
    where
    double : ℕ-multiple A 2 x ≡ AbGroupStr.0g (snd A)
    double = cong (AbGroupStr._+_ (snd A) x) (AbGroupStr.+IdR (snd A) x) ∙ two

  representative-class-zero : Eta3Divisible → ρ ≡ AbGroupStr.0g (snd P₉)
  representative-class-zero = PT.rec (ST.squash₂ _ _) λ { (z , star) →
    two-and-three-zero P₉ ρ representative-two-torsion (representative-three-torsion z star) }

  pointed-null→representative-null : representative₉∙ ≡ const∙ (S₊∙ 9) (S₊∙ 3)
    → Representative₉Null
  pointed-null→representative-null p s = cong (λ f → fst f s) p

  -- The only truncation in the whole chain: mere existence of an explicit
  -- nullhomotopy of the representative.  Everything downstream is untruncated.
  null-from-eta3 : Eta3Divisible → PT.∥ Representative₉Null ∥₁
  null-from-eta3 star = PT.map pointed-null→representative-null
    (Iso.fun (ST.PathIdTrunc₀Iso {a = representative₉∙} {b = const∙ (S₊∙ 9) (S₊∙ 3)})
      (representative-class-zero star))

  assoc-from-eta3 : Eta3Divisible → PT.∥ TotalAssoc ∥₁
  assoc-from-eta3 star = PT.map representative₉-null→TotalAssoc (null-from-eta3 star)
