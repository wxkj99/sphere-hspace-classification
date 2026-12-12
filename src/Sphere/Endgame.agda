{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Endgame where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; lUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence using (ua-gluePt; ua-ungluePath)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs)
import Cubical.Data.Int as Z
import Cubical.Data.Nat as N
open import Cubical.Data.Sigma
import Cubical.Data.Bool as Bool
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp using (Susp∙; suspFun∙; congSuspEquiv; IsoS³S3; north; south; merid; suspFun∙Comp)
import Cubical.HITs.Pushout as PO
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙; πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.LES using (module πLES; module ΩLES)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'; suspMapπ'Hom; botᵣ; IsoΩSphereMapᵣ; πGr≅π'Grᵣ; suspMapπ; Ωσ→suspMap; isSurjectiveSuspMap)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; flipΩIso; flipΩPath)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant-π')
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.HopfInvariant.Homomorphism
  using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/2≅Bool)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·; homPresℤ·; ℤ·≡·; groupEquivPresGen)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (multₗHom; negGroupHom; module AbGroupTheory)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)

open import Quaternion.Sphere using (S³'≃S³)
open import Annihilator.QuaternionicHopf using (totalS⁷)
open import Annihilator.WhiteheadHopf4 using (Whitehead-square₄-Hopf-abs≡2)
import Sphere.LInput as L
open import Sphere.Moore using (M₄; M₄∙; incl∙; q; q∙; deg2∙; pointed-class-equal)
open import Sphere.MooreAlgebra
  using (TwoM₄NonNull; η₄; η₅; double-lift; moore-identity; π₅S⁴-cases; equiv-reflect-zero)
open import Cubical.Homotopy.Group.Pi3S2 using (π₂S³-gen-by-HopfMap)
open import Cubical.Homotopy.Group.Pi4S3.Summary using (π₄S³≃ℤ/2ℤ)
import Sphere.Assembly as Asm
import Sphere.MooreAlgebra as MA
open import Sphere.CofibExact using (Exact)
open import Sphere.Assembly
  using (G; πAb; twelve-annihilates; module Multiples;
         module MooreCone; module MooreExact)
open import Sphere.EMDetect using (ℕ-multiple; hom-multiple)
open import Sphere.AssocFromEta public using (Eta3Divisible)
open import Sphere.AssocFromEta using (Q₉; Σ₈₅; assoc-from-eta3)
open import Obstruction.SphereRepresentative using (HopfCube₉₆∙)
open import Reduction.Associativity using (TotalAssoc)

-- P1 coordinates: precisely the totalS⁷ equivalence, reversed, followed
-- by the projection and suspension of S³'≃S³ followed by IsoS³S3.
-- No orientation of either sphere equivalence is assumed.
sphere₃ : L.X ≃∙ S₊∙ 3
sphere₃ = isoToEquiv (compIso (equivToIso S³'≃S³) IsoS³S3) , refl

sphere₄ : L.B ≃∙ S₊∙ 4
sphere₄ = congSuspEquiv (fst sphere₃) , refl

total₇ : L.T ≃∙ S₊∙ 7
total₇ = isoToEquiv totalS⁷ , refl

ν₄∙ : S₊∙ 7 →∙ S₊∙ 4
ν₄∙ = ≃∙map sphere₄ ∘∙ (L.pr ∘∙ ≃∙map (invEquiv∙ total₇))

ν₄ : fst (π'Gr 6 (S₊∙ 4))
ν₄ = ST.∣ ν₄∙ ∣₂

HopfOne : Type₀
HopfOne = abs (HopfInvariant-π' 2 ν₄) ≡ 1

η₃ : S₊∙ 4 →∙ S₊∙ 3
η₃ = suspMap 2 HopfMap

β∙ : S₊∙ 6 →∙ S₊∙ 3
β∙ = η₃ ∘∙ (η₄ ∘∙ η₅)

β : fst G
β = ST.∣ β∙ ∣₂

-- π'Gr n is π_{n+1}; these maps have degrees 6→7→8→9.
E³ : GroupHom (π'Gr 5 (S₊∙ 3)) (π'Gr 8 (S₊∙ 6))
E³ = compGroupHom (suspMapπ'Hom 5)
  (compGroupHom (suspMapπ'Hom 6) (suspMapπ'Hom 7))

-- P3 is mere existence of an integer sign. This avoids choosing an
-- orientation and is sufficient because Eta3Divisible is a proposition.
HopfCube-desusp : Type₀
HopfCube-desusp = PT.∥ Σ[ s ∈ ℤ ]
  ((s ≡ pos 1) ⊎ (s ≡ negsuc 0)) ×
  (ST.∣ HopfCube₉₆∙ ∣₂ ≡ (s ℤ[ π'Gr 8 (S₊∙ 6) ]· fst E³ β)) ∥₁

w : fst (π'Gr 6 (S₊∙ 4))
w = ST.∣ L.whiteheadSquare₄ ∣₂

WhiteheadSquareNotEven : Type₀
WhiteheadSquareNotEven =
  PT.∥ Σ[ x ∈ fst (π'Gr 6 (S₊∙ 4)) ] w ≡ ·π' 6 x x ∥₁ → Empty.⊥

opaque
  whitehead-Hopf-abs : abs (HopfInvariant-π' 2 w) ≡ 2
  whitehead-Hopf-abs = Whitehead-square₄-Hopf-abs≡2

  -- The zero branch of §B needs only P3, not P1, P2, or S.
  hopfCube-zero : HopfCube-desusp → β ≡ 1π' 6
    → ST.∣ HopfCube₉₆∙ ∣₂ ≡ 1π' 9
  hopfCube-zero p3 zero = PT.rec (ST.squash₂ _ _)
    (λ { (s , sign , p) → p
      ∙ cong (s ℤ[ π'Gr 8 (S₊∙ 6) ]·_)
          (cong (fst E³) zero ∙ IsGroupHom.pres1 (snd E³))
      ∙ rUnitℤ· (π'Gr 8 (S₊∙ 6)) s }) p3

  eta3-zero : HopfCube-desusp → β ≡ 1π' 6 → Eta3Divisible
  eta3-zero p3 zero = PT.∣ const∙ (S₊∙ 8) (S₊∙ 5) ,
    hopfCube-zero p3 zero ∙ sym
      (cong (ℕ-multiple Q₉ 4)
        (sym (cong ST.∣_∣₂ (L.suspMap≡suspFun 7 (const∙ (S₊∙ 8) (S₊∙ 5))))
          ∙ IsGroupHom.pres1 (snd (suspMapπ'Hom {A = S₊∙ 5} 7)))
        ∙ Multiples.mul-zero Q₉ 4) ∣₁

  assoc-zero : HopfCube-desusp → β ≡ 1π' 6 → PT.∥ TotalAssoc ∥₁
  assoc-zero p3 zero = assoc-from-eta3 (eta3-zero p3 zero)

-- The lift required in §B.2 is not a consequence of the cardinality
-- bound alone. P2 makes i_* injective on π₅(S⁴), and exactness then makes
-- π₆(M₄) → π₆(cofib incl) surjective. This uses only the stated inputs.
opaque
  incl-η₄-nonzero : TwoM₄NonNull
    → ST.∣ incl∙ ∘∙ η₄ ∣₂ ≡ 1π' 5 → Empty.⊥
  incl-η₄-nonzero nonnull zero = PT.rec Empty.isProp⊥
    (λ p → PT.rec Empty.isProp⊥
      (λ h → nonnull PT.∣ p ∙ cong (_∘∙ q∙) h
        ∙ constantPointed≡ (const∙ (S₊∙ 5) M₄∙ ∘∙ q∙) refl ∣₁)
      (Iso.fun ST.PathIdTrunc₀Iso zero))
    (moore-identity nonnull)

  incl-π₅-injective : TwoM₄NonNull
    → isInjective (π'∘∙Hom 4 incl∙)
  incl-π₅-injective nonnull a ia = PT.rec (ST.squash₂ _ _)
    select (π₅S⁴-cases a)
    where
    select : (a ≡ 1π' 5) ⊎ (a ≡ ST.∣ η₄ ∣₂) → a ≡ 1π' 5
    select (inl p) = p
    select (inr p) = Empty.rec (incl-η₄-nonzero nonnull
      (cong (fst (π'∘∙Hom 4 incl∙)) (sym p) ∙ ia))

  moore-boundary₆-zero : TwoM₄NonNull → (c : π' 6 MooreCone.C)
    → fst (MooreExact.boundary 4 (0 , refl)) c ≡ 1π' 5
  moore-boundary₆-zero nonnull c = incl-π₅-injective nonnull _
    (MooreExact.boundary-exact-A 4 (0 , refl) _ .snd PT.∣ c , refl ∣₁)

  moore-quotient-surjective : TwoM₄NonNull
    → isSurjective (π'∘∙Hom 5 MooreCone.j)
  moore-quotient-surjective nonnull c =
    MooreExact.boundary-exact-C 4 (0 , refl) c .fst
      (moore-boundary₆-zero nonnull c)

-- Primary decomposition, with no choice or decidable equality of G.
module Primary (A : AbGroup ℓ-zero)
  (twelve : (x : fst A) → ℕ-multiple A 12 x ≡ AbGroupStr.0g (snd A)) where
  private
    module A = AbGroupStr (snd A)
    module T = GroupTheory (AbGroup→Group A)
    module M = Multiples A
  two-part three-part : fst A → fst A
  two-part x = M.mul 9 x
  three-part x = A.- M.mul 8 x

  opaque
    two-part-four : (x : fst A) → M.mul 4 (two-part x) ≡ A.0g
    two-part-four x = sym (M.mul-compose 4 9 x)
      ∙ M.mul-compose 3 12 x ∙ cong (M.mul 3) (twelve x) ∙ M.mul-zero 3

    three-part-three : (x : fst A) → M.mul 3 (three-part x) ≡ A.0g
    three-part-three x = sym (hom-multiple {A = A} {B = A} neg 3 (M.mul 8 x))
      ∙ cong A.-_ (sym (M.mul-compose 3 8 x)
        ∙ M.mul-compose 2 12 x ∙ cong (M.mul 2) (twelve x) ∙ M.mul-zero 2)
      ∙ T.inv1g
      where
      neg : AbGroupHom A A
      neg = negGroupHom A A idGroupHom

    decomposition : (x : fst A) → A._+_ (two-part x) (three-part x) ≡ x
    decomposition x = sym (A.+Assoc x (M.mul 8 x) (A.- M.mul 8 x))
      ∙ cong (A._+_ x) (A.+InvR (M.mul 8 x)) ∙ A.+IdR x

    three-torsion-four : (t : fst A) → M.mul 3 t ≡ A.0g → M.mul 4 t ≡ t
    three-torsion-four t p = cong (A._+_ t) p ∙ A.+IdR t

    -- This is the corrected coefficient calculation in §B.5.
    three-torsion-minus-two : (t : fst A) → M.mul 3 t ≡ A.0g
      → A.- M.mul 2 t ≡ M.mul 4 t
    three-torsion-minus-two t p = sym (T.invUniqueL p)
      ∙ sym (three-torsion-four t p)

module GPrimary = Primary G twelve-annihilates

R₈ : AbGroup ℓ-zero
R₈ = πAb 6 (S₊∙ 5)

E² : AbGroupHom G R₈
E² = compGroupHom (suspMapπ'Hom 5) (suspMapπ'Hom 6)

Σ₈ : AbGroupHom R₈ Q₉
Σ₈ = suspMapπ'Hom 7

-- All sums and inverses of the suspension classes used in the paper
-- remain suspensions. This works on classes, then chooses a pointed
-- representative under propositional truncation; no extra Freudenthal
-- surjectivity claim at π₉(S⁶) is needed.
opaque
  suspension-class-representative : (y : fst R₈)
    → PT.∥ Σ[ z ∈ (S₊∙ 8 →∙ S₊∙ 5) ] fst Σ₈ y ≡ ST.∣ Σ₈₅ z ∣₂ ∥₁
  suspension-class-representative = ST.elim
    (λ _ → isProp→isSet PT.squash₁)
    (λ z → PT.∣ z , cong ST.∣_∣₂ (L.suspMap≡suspFun 7 z) ∣₁)

  fourfold-suspension→eta3 : (y : fst R₈)
    → ST.∣ HopfCube₉₆∙ ∣₂ ≡ ℕ-multiple Q₉ 4 (fst Σ₈ y)
    → Eta3Divisible
  fourfold-suspension→eta3 y p = PT.map
    (λ { (z , q) → z , p ∙ cong (ℕ-multiple Q₉ 4) q })
    (suspension-class-representative y)

  -- Integer signs commute with suspension and with fourfold addition.
  signed-fourfold-suspension→eta3 : (s : ℤ) (y : fst R₈)
    → ST.∣ HopfCube₉₆∙ ∣₂ ≡
      (s ℤ[ π'Gr 8 (S₊∙ 6) ]· ℕ-multiple Q₉ 4 (fst Σ₈ y))
    → Eta3Divisible
  signed-fourfold-suspension→eta3 s y p =
    fourfold-suspension→eta3 (fst (multₗHom R₈ s) y)
      (p ∙ hom-multiple {A = Q₉} {B = Q₉} (multₗHom Q₉ s) 4 (fst Σ₈ y)
        ∙ cong (ℕ-multiple Q₉ 4) (sym (homPresℤ· Σ₈ y s)))

-- Pure additive bookkeeping in the last paragraph of §B.
-- D = E³, sigma = the last suspension, v is the signed Eν₄.
-- The hypotheses here are intermediate equations, NOT extra parameters
-- for the requested final theorem.
module LastStep
  (A R Q : AbGroup ℓ-zero)
  (twelve : (x : fst A) → ℕ-multiple A 12 x ≡ AbGroupStr.0g (snd A))
  (e : AbGroupHom A R) (sigma : AbGroupHom R Q) where
  private
    module A = AbGroupStr (snd A)
    module R = AbGroupStr (snd R)
    module Q = AbGroupStr (snd Q)
    module QM = Multiples Q
    module P = Primary A twelve
    D : AbGroupHom A Q
    D = compGroupHom e sigma
    module QT = GroupTheory (AbGroup→Group Q)
    neg : AbGroupHom Q Q
    neg = negGroupHom Q Q idGroupHom

  opaque
    minus-two-of-three : (t : fst Q) → QM.mul 3 t ≡ Q.0g
      → QM.mul 2 (Q.- t) ≡ QM.mul 4 t
    minus-two-of-three t p = sym (hom-multiple {A = Q} {B = Q} neg 2 t)
      ∙ sym (QT.invUniqueL p)
      ∙ sym (cong (Q._+_ t) p ∙ Q.+IdR t)

    fourfold : (κ b : fst A) (v : fst R)
      → b ≡ ℕ-multiple A 2 (P.two-part κ)
      → fst D κ ≡ QM.mul 2 (fst sigma v)
      → fst D b ≡ QM.mul 4 (fst sigma (R._+_ v (fst e (P.three-part κ))))
    fourfold κ b v beta-part kappa-susp =
      cong (fst D) beta-part
      ∙ hom-multiple {A = A} {B = Q} D 2 (P.two-part κ)
      ∙ cong (QM.mul 2) subtract
      ∙ IsGroupHom.pres· (snd (multₗHom Q (pos 2))) (fst D κ) (Q.- t)
      ∙ cong₂ Q._+_
          (cong (QM.mul 2) kappa-susp ∙ sym (QM.mul-compose 2 2 (fst sigma v)))
          (minus-two-of-three t torsion)
      ∙ sym (IsGroupHom.pres· (snd (multₗHom Q (pos 4))) (fst sigma v) t)
      ∙ cong (QM.mul 4) (sym (IsGroupHom.pres· (snd sigma) v (fst e (P.three-part κ))))
      where
      t : fst Q
      t = fst D (P.three-part κ)
      torsion : QM.mul 3 t ≡ Q.0g
      torsion = sym (hom-multiple {A = A} {B = Q} D 3 (P.three-part κ))
        ∙ cong (fst D) (P.three-part-three κ) ∙ IsGroupHom.pres1 (snd D)
      sum : Q._+_ (fst D (P.two-part κ)) t ≡ fst D κ
      sum = sym (IsGroupHom.pres· (snd D) (P.two-part κ) (P.three-part κ))
        ∙ cong (fst D) (P.decomposition κ)
      subtract : fst D (P.two-part κ) ≡ Q._+_ (fst D κ) (Q.- t)
      subtract = sym (Q.+IdR (fst D (P.two-part κ)))
        ∙ cong (Q._+_ (fst D (P.two-part κ))) (sym (Q.+InvR t))
        ∙ Q.+Assoc (fst D (P.two-part κ)) t (Q.- t)
        ∙ cong (Q._+ (Q.- t)) sum

opaque
  eta3-from-two-equations : HopfCube-desusp → (κ : fst G) (v : fst R₈)
    → β ≡ ℕ-multiple G 2 (GPrimary.two-part κ)
    → fst E³ κ ≡ ℕ-multiple Q₉ 2 (fst Σ₈ v)
    → Eta3Divisible
  eta3-from-two-equations p3 κ v bp ke = PT.rec PT.squash₁
    (λ { (s , sign , p) → signed-fourfold-suspension→eta3 s
      (AbGroupStr._+_ (snd R₈) v (fst E² (GPrimary.three-part κ)))
      (p ∙ cong (s ℤ[ π'Gr 8 (S₊∙ 6) ]·_)
        (LastStep.fourfold G R₈ Q₉ twelve-annihilates E² Σ₈ κ β v bp ke)) }) p3

P₇ : AbGroup ℓ-zero
P₇ = πAb 5 (S₊∙ 4)

E₆ : AbGroupHom G P₇
E₆ = suspMapπ'Hom 5

E₇ : AbGroupHom P₇ R₈
E₇ = suspMapπ'Hom 6

-- The integer calculation of §B.1, once LES exactness has supplied m.
opaque
  hopf-coefficient-abs : HopfOne → (κ : fst G) (m : ℤ)
    → w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    → abs m ≡ 2
  hopf-coefficient-abs hopf-one κ m split =
    sym (N.·-identityʳ (abs m))
      ∙ cong (N._·_ (abs m)) (sym hopf-one)
      ∙ sym (Z.abs· m (HopfInvariant-π' 2 ν₄))
      ∙ cong abs (sym hopf-equation)
      ∙ whitehead-Hopf-abs
    where
    H : GroupHom (π'Gr 6 (S₊∙ 4)) ℤGroup
    H = GroupHom-HopfInvariant-π' 2
    hopf-equation : HopfInvariant-π' 2 w ≡ Z._·_ m (HopfInvariant-π' 2 ν₄)
    hopf-equation = cong (fst H) split
      ∙ IsGroupHom.pres· (snd H) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
      ∙ cong₂ Z._+_ (L.L3 κ) (homPresℤ· H ν₄ m)
      ∙ Z.+Comm (pos 0) (m ℤ[ ℤGroup ]· HopfInvariant-π' 2 ν₄)
      ∙ sym (ℤ·≡· m (HopfInvariant-π' 2 ν₄))

  hopf-coefficient-two : HopfOne → (κ : fst G) (m : ℤ)
    → w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    → (m ≡ pos 2) ⊎ (m ≡ negsuc 1)
  hopf-coefficient-two one κ m p = Z.abs→⊎ m 2 (hopf-coefficient-abs one κ m p)

opaque
  signed-multiple-even : (A : AbGroup ℓ-zero) (u : fst A) (m : ℤ)
    → (m ≡ pos 2) ⊎ (m ≡ negsuc 1)
    → Σ[ a ∈ fst A ] (m ℤ[ AbGroup→Group A ]· u) ≡ ℕ-multiple A 2 a
  signed-multiple-even A u m (inl p) = u , cong (_ℤ[ AbGroup→Group A ]· u) p
  signed-multiple-even A u m (inr p) = AbGroupStr.-_ (snd A) u ,
    cong (_ℤ[ AbGroup→Group A ]· u) p
      ∙ sym (cong (AbGroupStr._+_ (snd A) (AbGroupStr.-_ (snd A) u))
          (AbGroupStr.+IdR (snd A) (AbGroupStr.-_ (snd A) u)))

  hopf-split-even : HopfOne → (κ : fst G) (m : ℤ)
    → w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    → Σ[ a ∈ fst P₇ ] w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (ℕ-multiple P₇ 2 a)
  hopf-split-even one κ m p = fst choice ,
    p ∙ cong (AbGroupStr._+_ (snd P₇) (fst E₆ κ)) (snd choice)
    where
    choice : Σ[ a ∈ fst P₇ ] (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄) ≡ ℕ-multiple P₇ 2 a
    choice = signed-multiple-even P₇ ν₄ m (hopf-coefficient-two one κ m p)

  -- E²w = 0 by L2. Thus w = Eκ + 2a implies
  -- E³κ = 2Σ(-Ea), with an explicit desuspended witness.
  split-suspension-double : (κ : fst G) (a : fst P₇)
    → w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (ℕ-multiple P₇ 2 a)
    → fst E³ κ ≡ ℕ-multiple Q₉ 2
      (fst Σ₈ (AbGroupStr.-_ (snd R₈) (fst E₇ a)))
  split-suspension-double κ a p = GroupTheory.invUniqueL (AbGroup→Group Q₉) sum-zero
    ∙ hom-multiple {A = Q₉} {B = Q₉} (negGroupHom Q₉ Q₉ idGroupHom) 2 (fst E²' a)
    ∙ cong (ℕ-multiple Q₉ 2) (sym (IsGroupHom.presinv (snd Σ₈) (fst E₇ a)))
    where
    E²' : AbGroupHom P₇ Q₉
    E²' = compGroupHom E₇ Σ₈
    sum-zero : AbGroupStr._+_ (snd Q₉) (fst E³ κ)
        (ℕ-multiple Q₉ 2 (fst E²' a)) ≡ AbGroupStr.0g (snd Q₉)
    sum-zero = cong (AbGroupStr._+_ (snd Q₉) (fst E³ κ))
        (sym (hom-multiple {A = P₇} {B = Q₉} E²' 2 a))
      ∙ sym (IsGroupHom.pres· (snd E²') (fst E₆ κ) (ℕ-multiple P₇ 2 a))
      ∙ cong (fst E²') (sym p)
      ∙ cong (fst Σ₈) L.L2 ∙ IsGroupHom.pres1 (snd Σ₈)





-- Keep the homotopy degree symbolic in these generic naturality proofs.
-- Specializing them at degree 7 must not unfold seven loop equivalences.
module SuspensionCoordinates where
  Left Right : (n : ℕ) (A : Pointed₀)
    → GroupEquiv (πGr (suc n) (Susp∙ (typ A))) (π'Gr (suc n) (Susp∙ (typ A)))
  Left n A = GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr (suc n) (Susp∙ (typ A))))
  Right n A = GroupIso→GroupEquiv (πGr≅π'Grᵣ n A)

  change : (n : ℕ) (A : Pointed₀)
    → GroupEquiv (π'Gr (suc n) (Susp∙ (typ A))) (π'Gr (suc n) (Susp∙ (typ A)))
  change n A = compGroupEquiv (invGroupEquiv (Left n A)) (Right n A)

  opaque
    flip-natural-path : (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
      → PathP (λ i → flipΩPath {A = A} n i →∙ flipΩPath {A = B} n i)
        (Ω^→ (suc n) f) (Ω^→ n (Ω→ f))
    flip-natural-path 0 f = refl
    flip-natural-path (suc n) f i = Ω→ (flip-natural-path n f i)

    flip-natural : (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
      (p : typ ((Ω^ (suc n)) A))
      → Iso.fun (flipΩIso {A = B} n) (fst (Ω^→ (suc n) f) p)
        ≡ fst (Ω^→ n (Ω→ f)) (Iso.fun (flipΩIso {A = A} n) p)
    flip-natural n {A} f p = fromPathP
      (λ i → fst (flip-natural-path n f i)
        (transport-filler (cong typ (flipΩPath {A = A} n)) p i))

    bot-natural : (n : ℕ) (A B : Pointed₀)
      (f : Susp∙ (typ A) →∙ Susp∙ (typ B))
      (g : S₊∙ (suc n) →∙ Ω (Susp∙ (typ A)))
      → f ∘∙ botᵣ (suc n) g ≡ botᵣ (suc n) (Ω→ f ∘∙ g)
    bot-natural n A B f g = ΣPathP
      (funExt (λ { north → snd f
                 ; south → snd f
                 ; (merid a i) j → doubleCompPath-filler
                     (sym (snd f)) (cong (fst f) (fst g a)) (snd f) j i })
        , (sym (lUnit (snd f)) ◁ (λ i j → snd f (i ∨ j))))

    right-natural-pointed : (n : ℕ) (A B : Pointed₀)
      (f : Susp∙ (typ A) →∙ Susp∙ (typ B))
      (p : typ ((Ω^ (suc (suc n))) (Susp∙ (typ A))))
      → f ∘∙ Iso.fun (IsoΩSphereMapᵣ {A = A} (suc n)) p
        ≡ Iso.fun (IsoΩSphereMapᵣ {A = B} (suc n)) (fst (Ω^→ (suc (suc n)) f) p)
    right-natural-pointed n A B f p =
      bot-natural n A B f (Ω→SphereMap (suc n) (Iso.fun (flipΩIso (suc n)) p))
      ∙ cong (botᵣ (suc n))
          (funExt⁻ (cong fst (Ω^→≈post∘∙ n (Ω→ f))) (Iso.fun (flipΩIso (suc n)) p))
      ∙ cong (λ q → botᵣ (suc n) (Ω→SphereMap (suc n) q))
          (sym (flip-natural (suc n) f p))

    left-natural : (n : ℕ) (A B : Pointed₀)
      (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) (p : π (suc (suc n)) (Susp∙ (typ A)))
      → fst (π'∘∙Hom (suc n) f) (fst (fst (Left n A)) p)
        ≡ fst (fst (Left n B)) (fst (πHom (suc n) f) p)
    left-natural n A B f = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (Ω^→≈post∘∙ (suc n) f)) p))

    right-natural : (n : ℕ) (A B : Pointed₀)
      (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) (p : π (suc (suc n)) (Susp∙ (typ A)))
      → fst (π'∘∙Hom (suc n) f) (fst (fst (Right n A)) p)
        ≡ fst (fst (Right n B)) (fst (πHom (suc n) f) p)
    right-natural n A B f = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (right-natural-pointed n A B f p))

    change-natural : (n : ℕ) (A B : Pointed₀)
      (f : Susp∙ (typ A) →∙ Susp∙ (typ B)) (x : π' (suc (suc n)) (Susp∙ (typ A)))
      → fst (fst (change n B)) (fst (π'∘∙Hom (suc n) f) x)
        ≡ fst (π'∘∙Hom (suc n) f) (fst (fst (change n A)) x)
    change-natural n A B f x =
      cong (fst (fst (change n B)) ∘ fst (π'∘∙Hom (suc n) f))
        (sym (secEq (fst (Left n A)) x))
      ∙ cong (fst (fst (change n B)))
          (left-natural n A B f (invEq (fst (Left n A)) x))
      ∙ cong (fst (fst (Right n B)))
          (retEq (fst (Left n B)) (fst (πHom (suc n) f) (invEq (fst (Left n A)) x)))
      ∙ sym (right-natural n A B f (invEq (fst (Left n A)) x))


opaque
  integral-automorphism-sign : (A : Group₀) (e : GroupEquiv A ℤGroup)
    (u : fst A) → fst (fst e) u ≡ pos 1 → (c : GroupEquiv A A)
    → (fst (fst c) u ≡ u) ⊎ (fst (fst c) u ≡ GroupStr.inv (snd A) u)
  integral-automorphism-sign A e u degree c
    with groupEquivPresGen A e u (inl degree) (compGroupEquiv c e)
  ... | inl p = inl (sym (retEq (fst e) (fst (fst c) u))
    ∙ cong (invEq (fst e)) (p ∙ sym degree) ∙ retEq (fst e) u)
  ... | inr p = inr (sym (retEq (fst e) (fst (fst c) u))
    ∙ cong (invEq (fst e))
        (p ∙ cong Z.-_ (sym degree) ∙ sym (IsGroupHom.presinv (snd e) u))
    ∙ retEq (fst e) (GroupStr.inv (snd A) u))

module CoordinateSign (n : ℕ) where
  open SuspensionCoordinates
  private
    U : Pointed₀
    U = S₊∙ (suc n)
    ι : fst (π'Gr (suc n) (S₊∙ (suc (suc n))))
    ι = ST.∣ idfun∙ (S₊∙ (suc (suc n))) ∣₂

  opaque
    generator-sign : (fst (fst (change n U)) ι ≡ ι)
      ⊎ (fst (fst (change n U)) ι ≡ GroupStr.inv (snd (π'Gr (suc n) (S₊∙ (suc (suc n))))) ι)
    generator-sign = integral-automorphism-sign (π'Gr (suc n) (S₊∙ (suc (suc n))))
      (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ (suc n))) ι (πₙ'Sⁿ≅ℤ-idfun∙ (suc n)) (change n U)

    positive : fst (fst (change n U)) ι ≡ ι
      → (A : Pointed₀) (x : π' (suc (suc n)) (Susp∙ (typ A)))
      → fst (fst (change n A)) x ≡ x
    positive p A = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst (fst (change n A))) (sym (cong ST.∣_∣₂ (∘∙-idˡ g)))
      ∙ change-natural n U A g ι
      ∙ cong (fst (π'∘∙Hom (suc n) g)) p
      ∙ cong ST.∣_∣₂ (∘∙-idˡ g)

    negative : fst (fst (change n U)) ι
        ≡ GroupStr.inv (snd (π'Gr (suc n) (S₊∙ (suc (suc n))))) ι
      → (A : Pointed₀) (x : π' (suc (suc n)) (Susp∙ (typ A)))
      → fst (fst (change n A)) x ≡ GroupStr.inv (snd (π'Gr (suc n) (Susp∙ (typ A)))) x
    negative p A = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst (fst (change n A))) (sym (cong ST.∣_∣₂ (∘∙-idˡ g)))
      ∙ change-natural n U A g ι
      ∙ cong (fst (π'∘∙Hom (suc n) g)) p
      ∙ IsGroupHom.presinv (snd (π'∘∙Hom (suc n) g)) ι
      ∙ cong (GroupStr.inv (snd (π'Gr (suc n) (Susp∙ (typ A)))))
          (cong ST.∣_∣₂ (∘∙-idˡ g))

    uniform-sign :
      ((A : Pointed₀) (x : π' (suc (suc n)) (Susp∙ (typ A)))
        → fst (fst (change n A)) x ≡ x)
      ⊎ ((A : Pointed₀) (x : π' (suc (suc n)) (Susp∙ (typ A)))
        → fst (fst (change n A)) x ≡ GroupStr.inv (snd (π'Gr (suc n) (Susp∙ (typ A)))) x)
    uniform-sign with generator-sign
    ... | inl p = inl (positive p)
    ... | inr p = inr (negative p)


module BoundaryCoordinates (n : ℕ) (A : Pointed₀)
  (d : GroupHom (πGr (suc n) (Susp∙ (typ A))) (πGr n A))
  (section : (x : π (suc n) A) → fst d (suspMapπ (suc n) x) ≡ x) where
  private
    module SC = SuspensionCoordinates
  source : GroupEquiv (πGr n A) (π'Gr n A)
  source = GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr n A))

  boundary : GroupHom (π'Gr (suc n) (Susp∙ (typ A))) (π'Gr n A)
  boundary = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (SC.Left n A)))
    (compGroupHom d (GroupEquiv→GroupHom source))

  opaque
    suspension-square : (x : π (suc n) A)
      → fst (fst (SC.Right n A)) (suspMapπ (suc n) x)
        ≡ suspMapπ' n (fst (fst source) x)
    suspension-square = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (ua-ungluePath (isoToEquiv (IsoΩSphereMapᵣ {A = A} (suc n)))
        (λ i → Ωσ→suspMap {A = A} n i
          (ua-gluePt (isoToEquiv (IsoΩSphereMap {A = A} (suc n))) i p))))

    left-section : (x : π (suc n) A)
      → fst boundary (fst (fst (SC.Left n A)) (suspMapπ (suc n) x))
        ≡ fst (fst source) x
    left-section x = cong (fst (fst source) ∘ fst d)
      (retEq (fst (SC.Left n A)) (suspMapπ (suc n) x))
      ∙ cong (fst (fst source)) (section x)

    right-as-change : (y : π (suc (suc n)) (Susp∙ (typ A)))
      → fst (fst (SC.Right n A)) y
        ≡ fst (fst (SC.change n A)) (fst (fst (SC.Left n A)) y)
    right-as-change y = sym (cong (fst (fst (SC.Right n A)))
      (retEq (fst (SC.Left n A)) y))

    positive-section : ((x : π' (suc (suc n)) (Susp∙ (typ A)))
      → fst (fst (SC.change n A)) x ≡ x)
      → (x : π' (suc n) A) → fst boundary (suspMapπ' n x) ≡ x
    positive-section sign x =
      cong (fst boundary) (cong (suspMapπ' n) (sym (secEq (fst source) x))
        ∙ sym (suspension-square y))
      ∙ cong (fst boundary) (right-as-change (suspMapπ (suc n) y)
        ∙ sign (fst (fst (SC.Left n A)) (suspMapπ (suc n) y)))
      ∙ left-section y ∙ secEq (fst source) x
      where
      y : π (suc n) A
      y = invEq (fst source) x

    negative-section : ((x : π' (suc (suc n)) (Susp∙ (typ A)))
      → fst (fst (SC.change n A)) x
        ≡ GroupStr.inv (snd (π'Gr (suc n) (Susp∙ (typ A)))) x)
      → (x : π' (suc n) A) → fst boundary (suspMapπ' n x)
        ≡ GroupStr.inv (snd (π'Gr n A)) x
    negative-section sign x =
      cong (fst boundary) (cong (suspMapπ' n) (sym (secEq (fst source) x))
        ∙ sym (suspension-square y))
      ∙ cong (fst boundary) (right-as-change (suspMapπ (suc n) y)
        ∙ sign (fst (fst (SC.Left n A)) (suspMapπ (suc n) y)))
      ∙ IsGroupHom.presinv (snd boundary) (fst (fst (SC.Left n A)) (suspMapπ (suc n) y))
      ∙ cong (GroupStr.inv (snd (π'Gr n A))) (left-section y ∙ secEq (fst source) x)
      where
      y : π (suc n) A
      y = invEq (fst source) x

    section-sign :
      ((x : π' (suc n) A) → fst boundary (suspMapπ' n x) ≡ x)
      ⊎ ((x : π' (suc n) A) → fst boundary (suspMapπ' n x)
        ≡ GroupStr.inv (snd (π'Gr n A)) x)
    section-sign with CoordinateSign.uniform-sign n
    ... | inl p = inl (positive-section (p A))
    ... | inr p = inr (negative-section (p A))

module HopfBoundary = BoundaryCoordinates 5 L.X L.boundary₇ L.L1


-- Generic 3×3 coordinate computation, before substituting the degree-2
-- map. Keeping f symbolic avoids normalizing that map's sphere loops.
module CofibreQuotientCoordinates (A B : Pointed₀) (f : A →∙ B) where
  F : Type₀
  F = PO.cofib (fst f)
  C : Type₀
  C = PO.cofib {B = F} PO.inr
  quotient : F → typ (Susp∙ (typ A))
  quotient (PO.inl _) = north
  quotient (PO.inr _) = south
  quotient (PO.push a i) = merid a i
  coordinates : Iso C (typ (Susp∙ (typ A)))
  coordinates = PO.Iso-cofibInr-Susp f
  opaque
    cone-point : Iso.fun coordinates (PO.inl tt) ≡ south
    cone-point = refl

    quotient-coordinate : (m : F) → Iso.fun coordinates (PO.inr m) ≡ quotient m
    quotient-coordinate (PO.inl _) = refl
    quotient-coordinate (PO.inr _) = refl
    quotient-coordinate (PO.push a i) j =
      (cong-∙∙ PO.PushoutSusp→Susp refl (PO.push a) refl
        ∙ (λ k l → doubleCompPath-filler refl (merid a) refl (~ k) l)) j i

module MooreCoordinates = CofibreQuotientCoordinates (S₊∙ 4) (S₊∙ 4) deg2∙

moore-quotient-equiv : MooreCone.C ≃∙ S₊∙ 5
moore-quotient-equiv = isoToEquiv MooreCoordinates.coordinates ,
  MooreCoordinates.cone-point ∙ sym (merid north)

opaque
  quotient-is-q : (m : M₄) → MooreCoordinates.quotient m ≡ q m
  quotient-is-q (PO.inl _) = refl
  quotient-is-q (PO.inr _) = refl
  quotient-is-q (PO.push a i) = refl

  quotient-pointed-class :
    ST.∣ ≃∙map moore-quotient-equiv ∘∙ MooreCone.j ∣₂ ≡ ST.∣ q∙ ∣₂
  quotient-pointed-class = pointed-class-equal
    (isConnectedSubtr 5 1 (Cubical.HITs.Sn.sphereConnected 5))
    (≃∙map moore-quotient-equiv ∘∙ MooreCone.j) q∙
    (funExt (λ m → MooreCoordinates.quotient-coordinate m ∙ quotient-is-q m))


opaque
  moore-q-coordinate : (x : π' 6 M₄∙)
    → fst (fst (π'Iso 5 moore-quotient-equiv)) (fst (π'∘∙Hom 5 MooreCone.j) x)
      ≡ fst (π'∘∙Hom 5 q∙) x
  moore-q-coordinate = ST.elim (λ _ → ST.isSetPathImplicit) λ b →
    cong ST.∣_∣₂ (sym (∘∙-assoc (≃∙map moore-quotient-equiv) MooreCone.j b))
      ∙ cong (ST.map (_∘∙ b)) quotient-pointed-class

  moore-q-exact : Exact (π'∘∙Hom 5 incl∙) (π'∘∙Hom 5 q∙)
  moore-q-exact x .fst p = MooreExact.cofib-exact 5 (0 , refl) x .fst
    (equiv-reflect-zero (π'Iso 5 moore-quotient-equiv) _ (moore-q-coordinate x ∙ p))
  moore-q-exact x .snd p = sym (moore-q-coordinate x)
    ∙ cong (fst (fst (π'Iso 5 moore-quotient-equiv)))
        (MooreExact.cofib-exact 5 (0 , refl) x .snd p)
    ∙ IsGroupHom.pres1 (snd (π'Iso 5 moore-quotient-equiv))

  moore-q-surjective : TwoM₄NonNull → isSurjective (π'∘∙Hom 5 q∙)
  moore-q-surjective nonnull y = PT.map
    (λ { (x , p) → x , sym (moore-q-coordinate x)
      ∙ cong (fst (fst e)) p ∙ secEq (fst e) y })
    (moore-quotient-surjective nonnull (invEq (fst e) y))
    where
    e : GroupEquiv (π'Gr 5 MooreCone.C) (π'Gr 5 (S₊∙ 5))
    e = π'Iso 5 moore-quotient-equiv

  moore-η₅-lift : TwoM₄NonNull
    → PT.∥ Σ[ b ∈ π' 6 M₄∙ ] fst (π'∘∙Hom 5 q∙) b ≡ ST.∣ η₅ ∣₂ ∥₁
  moore-η₅-lift nonnull = moore-q-surjective nonnull ST.∣ η₅ ∣₂


standard : (n : ℕ) (A : Pointed₀) → GroupEquiv (πGr n A) (π'Gr n A)
standard n A = GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr n A))

opaque
  standard-natural : (n : ℕ) {A B : Pointed₀} (f : A →∙ B) (p : π (suc n) A)
    → fst (π'∘∙Hom n f) (fst (fst (standard n A)) p)
      ≡ fst (fst (standard n B)) (fst (πHom n f) p)
  standard-natural n f = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (Ω^→≈post∘∙ n f)) p))

module TransportedLES (n : ℕ) (T B X : Pointed₀) (f : T →∙ B)
  (fibre : ΩLES.fibf f ≃∙ X) where
  private
    module LES = πLES f
    d : GroupHom (πGr (suc n) B) (πGr n X)
    d = compGroupHom (LES.B→fib n) (πHom n (≃∙map fibre))
  boundary : GroupHom (π'Gr (suc n) B) (π'Gr n X)
  boundary = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (standard (suc n) B)))
    (compGroupHom d (GroupEquiv→GroupHom (standard n X)))

  opaque
    kernel-image : (x : π' (suc (suc n)) B)
      → fst boundary x ≡ 1π' (suc n)
      → isInIm (π'∘∙Hom (suc n) f) x
    kernel-image x p = PT.map
      (λ { (t , q) → fst (fst (standard (suc n) T)) t ,
        standard-natural (suc n) f t
        ∙ cong (fst (fst (standard (suc n) B))) q
        ∙ secEq (fst (standard (suc n) B)) x })
      (LES.Ker-B→fib⊂Im-A→B n y raw-zero)
      where
      y : π (suc (suc n)) B
      y = invEq (fst (standard (suc n) B)) x
      raw-zero : fst (LES.B→fib n) y ≡ GroupStr.1g (snd (πGr n (ΩLES.fibf f)))
      raw-zero = equiv-reflect-zero (πIso fibre n) _
        (equiv-reflect-zero (standard n X) _ p)

module HopfExact = TransportedLES 5 L.T L.B L.X L.pr L.fibre≃X

opaque
  hopf-boundary-kernel-image : (x : π' 7 L.B)
    → fst HopfBoundary.boundary x ≡ 1π' 6
    → isInIm (π'∘∙Hom 6 L.pr) x
  hopf-boundary-kernel-image = HopfExact.kernel-image


module KernelComplement (A B : AbGroup ℓ-zero)
  (e : AbGroupHom A B) (d : AbGroupHom B A) where
  private
    module A = AbGroupStr (snd A)
    module B = AbGroupStr (snd B)
  opaque
    complement : (w : fst B) (k : fst A) → fst d (fst e k) ≡ fst d w
      → Σ[ z ∈ fst B ] (fst d z ≡ A.0g) × (w ≡ B._+_ (fst e k) z)
    complement w k p = B._+_ w (B.- fst e k) ,
      (IsGroupHom.pres· (snd d) w (B.- fst e k)
        ∙ cong (A._+_ (fst d w)) (IsGroupHom.presinv (snd d) (fst e k) ∙ cong A.-_ p)
        ∙ A.+InvR (fst d w)) , sym
      (B.+Assoc (fst e k) w (B.- fst e k)
        ∙ cong (B._+ (B.- fst e k)) (B.+Comm (fst e k) w)
        ∙ sym (B.+Assoc w (fst e k) (B.- fst e k))
        ∙ cong (B._+_ w) (B.+InvR (fst e k)) ∙ B.+IdR w)

opaque
  sphere-total-generates : (n : ℕ) (T X : Pointed₀)
    (e : T ≃∙ S₊∙ (suc n)) (p : T →∙ X) (x : π' (suc n) T)
    → Σ[ m ∈ ℤ ] fst (π'∘∙Hom n p) x
      ≡ (m ℤ[ π'Gr n X ]· ST.∣ p ∘∙ ≃∙map (invEquiv∙ e) ∣₂)
  sphere-total-generates n T X e p x = fst gen ,
    cong (fst (π'∘∙Hom n p)) (sym (retEq (fst eπ) x))
      ∙ cong (fst h) (snd gen)
      ∙ homPresℤ· h ST.∣ idfun∙ (S₊∙ (suc n)) ∣₂ (fst gen)
      ∙ cong (fst gen ℤ[ π'Gr n X ]·_)
          (cong ST.∣_∣₂ (cong (p ∘∙_) (∘∙-idˡ (≃∙map (invEquiv∙ e)))))
    where
    eπ : GroupEquiv (π'Gr n T) (π'Gr n (S₊∙ (suc n)))
    eπ = π'Iso n e
    gen : Σ[ m ∈ ℤ ] fst (fst eπ) x
      ≡ (m ℤ[ π'Gr n (S₊∙ (suc n)) ]· ST.∣ idfun∙ (S₊∙ (suc n)) ∣₂)
    gen = πₙ'Sⁿ-gen-by-idfun n (fst (fst eπ) x)
    h : GroupHom (π'Gr n (S₊∙ (suc n))) (π'Gr n X)
    h = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv eπ)) (π'∘∙Hom n p)

  suspension-natural : (n : ℕ) {A B : Pointed₀} (f : A →∙ B)
    (x : π' (suc n) A)
    → fst (π'∘∙Hom (suc n) (suspFun∙ (fst f))) (suspMapπ' n x)
      ≡ suspMapπ' n (fst (π'∘∙Hom n f) x)
  suspension-natural n f = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
    (cong (suspFun∙ (fst f) ∘∙_) (L.suspMap≡suspFun n g)
      ∙ sym (suspFun∙Comp (fst f) (fst g))
      ∙ sym (L.suspMap≡suspFun n (f ∘∙ g)))

HopfSplit : Type₀
HopfSplit = PT.∥ Σ[ κ ∈ fst G ] Σ[ m ∈ ℤ ]
  w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄) ∥₁

-- Step 1 before H is applied. The possible coordinate sign is absorbed
-- into the choice of κ. No assertion that the sign is positive is made.
opaque
  hopf-splitting : HopfSplit
  hopf-splitting = choose HopfBoundary.section-sign
    where
    AX AB : AbGroup ℓ-zero
    AX = πAb 4 L.X
    AB = πAb 5 L.B
    ex : GroupEquiv (π'Gr 5 L.X) (π'Gr 5 (S₊∙ 3))
    ex = π'Iso 5 sphere₃
    eb : GroupEquiv (π'Gr 6 L.B) (π'Gr 6 (S₊∙ 4))
    eb = π'Iso 6 sphere₄
    wB : fst AB
    wB = invEq (fst eb) w
    d : AbGroupHom AB AX
    d = HopfBoundary.boundary
    E : AbGroupHom AX AB
    E = suspMapπ'Hom 5

    image-generator : (t : π' 7 L.T)
      → Σ[ m ∈ ℤ ] fst (fst eb) (fst (π'∘∙Hom 6 L.pr) t)
        ≡ (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
    image-generator t = fst gen ,
      sym (Sphere.MooreAlgebra.postcompose-classes 6 (≃∙map sphere₄) L.pr t)
        ∙ snd gen
        ∙ cong (fst gen ℤ[ π'Gr 6 (S₊∙ 4) ]·_)
            (cong ST.∣_∣₂ (∘∙-assoc (≃∙map sphere₄) L.pr (≃∙map (invEquiv∙ total₇))))
      where
      gen : Σ[ m ∈ ℤ ] fst (π'∘∙Hom 6 (≃∙map sphere₄ ∘∙ L.pr)) t
        ≡ (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ST.∣ (≃∙map sphere₄ ∘∙ L.pr) ∘∙ ≃∙map (invEquiv∙ total₇) ∣₂)
      gen = sphere-total-generates 6 L.T (S₊∙ 4) total₇ (≃∙map sphere₄ ∘∙ L.pr) t

    from-k : (k : fst AX) → fst d (fst E k) ≡ fst d wB → HopfSplit
    from-k k dk = PT.map finish (hopf-boundary-kernel-image z dz)
      where
      complement-data : Σ[ z ∈ fst AB ] (fst d z ≡ 1π' 6)
        × (wB ≡ AbGroupStr._+_ (snd AB) (fst E k) z)
      complement-data = KernelComplement.complement AX AB E d wB k dk
      z : fst AB
      z = fst complement-data
      dz : fst d z ≡ 1π' 6
      dz = fst (snd complement-data)
      finish : Σ[ t ∈ π' 7 L.T ] fst (π'∘∙Hom 6 L.pr) t ≡ z
        → Σ[ κ ∈ fst G ] Σ[ m ∈ ℤ ]
          w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
      finish (t , tz) = fst (fst ex) k , fst gen ,
        sym (secEq (fst eb) w)
          ∙ cong (fst (fst eb)) (snd (snd complement-data))
          ∙ IsGroupHom.pres· (snd eb) (fst E k) z
          ∙ cong₂ (AbGroupStr._+_ (snd P₇))
              (suspension-natural 5 (≃∙map sphere₃) k)
              (cong (fst (fst eb)) (sym tz) ∙ snd gen)
        where
        gen : Σ[ m ∈ ℤ ] fst (fst eb) (fst (π'∘∙Hom 6 L.pr) t)
          ≡ (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
        gen = image-generator t

    choose :
      ((x : fst AX) → fst d (fst E x) ≡ x)
      ⊎ ((x : fst AX) → fst d (fst E x) ≡ AbGroupStr.-_ (snd AX) x)
      → HopfSplit
    choose (inl p) = from-k (fst d wB) (p (fst d wB))
    choose (inr p) = from-k (AbGroupStr.-_ (snd AX) (fst d wB))
      (p (AbGroupStr.-_ (snd AX) (fst d wB))
        ∙ GroupTheory.invInv (AbGroup→Group AX) (fst d wB))


π₄S³-Bool : GroupEquiv (π'Gr 3 (S₊∙ 3)) BoolGroup
π₄S³-Bool = compGroupEquiv π₄S³≃ℤ/2ℤ (GroupIso→GroupEquiv ℤGroup/2≅Bool)

π₆S⁵-Bool : GroupEquiv (π'Gr 5 (S₊∙ 5)) BoolGroup
π₆S⁵-Bool = compGroupEquiv (invGroupEquiv Asm.suspension-π₅S⁴-equiv) MA.π₅S⁴-Bool

opaque
  η₃-generates : (x : π' 4 (S₊∙ 3))
    → PT.∥ Σ[ k ∈ ℤ ] x ≡ (k ℤ[ π'Gr 3 (S₊∙ 3) ]· ST.∣ η₃ ∣₂) ∥₁
  η₃-generates x = PT.map lift-generator (isSurjectiveSuspMap 0 x)
    where
    lift-generator : Σ[ a ∈ π' 3 (S₊∙ 2) ] suspMapπ' 2 a ≡ x
      → Σ[ k ∈ ℤ ] x ≡ (k ℤ[ π'Gr 3 (S₊∙ 3) ]· ST.∣ η₃ ∣₂)
    lift-generator (a , p) = fst gen , sym p ∙ cong (suspMapπ' 2) (snd gen)
      ∙ homPresℤ· (suspMapπ'Hom 2) ST.∣ HopfMap ∣₂ (fst gen)
      where
      gen : Σ[ k ∈ ℤ ] a ≡ (k ℤ[ π'Gr 2 (S₊∙ 2) ]· ST.∣ HopfMap ∣₂)
      gen = π₂S³-gen-by-HopfMap a

  η₃-nonzero : ST.∣ η₃ ∣₂ ≡ 1π' 4 → Empty.⊥
  η₃-nonzero p = PT.rec Empty.isProp⊥
    (λ { (k , q) → Asm.bool-generator-nonzero π₄S³-Bool
      (q ∙ cong (k ℤ[ π'Gr 3 (S₊∙ 3) ]·_) p ∙ rUnitℤ· (π'Gr 3 (S₊∙ 3)) k) })
    (η₃-generates (invEq (fst π₄S³-Bool) Bool.false))

  η₅-nonzero : TwoM₄NonNull → ST.∣ η₅ ∣₂ ≡ 1π' 6 → Empty.⊥
  η₅-nonzero nonnull p = incl-η₄-nonzero nonnull
    (cong (fst (π'∘∙Hom 4 incl∙))
      (equiv-reflect-zero Asm.suspension-π₅S⁴-equiv ST.∣ η₄ ∣₂ p)
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 4 incl∙)))

  η₅-is-generator : TwoM₄NonNull
    → ST.∣ η₅ ∣₂ ≡ invEq (fst π₆S⁵-Bool) Bool.false
  η₅-is-generator nonnull = Asm.nonzero-is-generator π₆S⁵-Bool ST.∣ η₅ ∣₂
    (η₅-nonzero nonnull)

opaque
  unfolding Asm.πE≅πS³
  projection-coordinate : (m : ℕ) (x : π' (4 N.+ m) Asm.E∙)
    → fst (fst (Asm.πE≅πS³ m)) x ≡ fst (π'∘∙Hom (3 N.+ m) Asm.projection∙) x
  projection-coordinate m x = refl

opaque
  projected-generator : fst (fst (Asm.πE≅πS³ 0)) Asm.ζ ≡ ST.∣ η₃ ∣₂
  projected-generator = Asm.nonzero-is-generator π₄S³-Bool _
    (λ p → Asm.bool-generator-nonzero Asm.π₄E≅Bool
      (equiv-reflect-zero (Asm.πE≅πS³ 0) Asm.ζ p))
    ∙ sym (Asm.nonzero-is-generator π₄S³-Bool ST.∣ η₃ ∣₂ η₃-nonzero)

  moore-restriction-η₃ : (g : M₄∙ →∙ Asm.E∙) → Asm.GeneratorMap g
    → ST.∣ Asm.projection∙ ∘∙ (g ∘∙ incl∙) ∣₂ ≡ ST.∣ η₃ ∣₂
  moore-restriction-η₃ g gen = cong (fst (π'∘∙Hom 3 Asm.projection∙)) gen
    ∙ sym (projection-coordinate 0 Asm.ζ) ∙ projected-generator

  moore-composition-η : (g : M₄∙ →∙ Asm.E∙) → Asm.GeneratorMap g
    → (a : S₊∙ 6 →∙ S₊∙ 4)
    → fst (Asm.moore-to-G g) ST.∣ incl∙ ∘∙ a ∣₂ ≡ ST.∣ η₃ ∘∙ a ∣₂
  moore-composition-η g gen a = projection-coordinate 2 ST.∣ g ∘∙ (incl∙ ∘∙ a) ∣₂
    ∙ cong ST.∣_∣₂
        (cong (Asm.projection∙ ∘∙_) (sym (∘∙-assoc g incl∙ a))
          ∙ sym (∘∙-assoc Asm.projection∙ (g ∘∙ incl∙) a))
    ∙ cong (ST.map (_∘∙ a)) (moore-restriction-η₃ g gen)

  moore-double-β : TwoM₄NonNull → (g : M₄∙ →∙ Asm.E∙) → Asm.GeneratorMap g
    → (b : π' 6 M₄∙) → fst (π'∘∙Hom 5 q∙) b ≡ ST.∣ η₅ ∣₂
    → ℕ-multiple G 2 (fst (Asm.moore-to-G g) b) ≡ β
  moore-double-β nonnull g gen b qb =
    sym (hom-multiple {A = πAb 4 M₄∙} {B = G} (Asm.moore-to-G g) 2 b)
    ∙ cong (fst (Asm.moore-to-G g))
        (cong (·π' 5 b) (GroupStr.·IdR (snd (π'Gr 5 M₄∙)) b)
          ∙ double-lift nonnull b qb)
    ∙ moore-composition-η g gen (η₄ ∘∙ η₅)

FourCases : (A : AbGroup ℓ-zero) → fst A → fst A → Type₀
FourCases A b x = (x ≡ AbGroupStr.0g (snd A))
  ⊎ ((x ≡ b) ⊎ ((x ≡ ℕ-multiple A 2 b) ⊎ (x ≡ ℕ-multiple A 3 b)))

-- Constructive two-by-two bookkeeping. No decidable equality of the
-- image group is assumed. The only case split is on the Bool source.
module CyclicExtension (A B : AbGroup ℓ-zero) (C : Group₀)
  (s : GroupHom BoolGroup (AbGroup→Group A)) (onto : isSurjective s)
  (i : AbGroupHom A B) (q : GroupHom (AbGroup→Group B) C)
  (exact : Exact i q) (eC : GroupEquiv C BoolGroup)
  (b : fst B) (qb : fst q b ≡ invEq (fst eC) Bool.false)
  (double : ℕ-multiple B 2 b ≡ fst i (fst s Bool.false)) where
  private
    module B = AbGroupStr (snd B)
    module C = GroupStr (snd C)
  opaque
    kernel-cases : (x : fst B) → fst q x ≡ C.1g
      → PT.∥ (x ≡ B.0g) ⊎ (x ≡ ℕ-multiple B 2 b) ∥₁
    kernel-cases x p = PT.rec PT.squash₁
      (λ { (a , ia) → PT.map (convert a ia) (onto a) }) (exact x .fst p)
      where
      convert : (a : fst A) → fst i a ≡ x
        → Σ[ c ∈ Bool.Bool ] fst s c ≡ a
        → (x ≡ B.0g) ⊎ (x ≡ ℕ-multiple B 2 b)
      convert a ia (Bool.true , sa) = inl
        (sym ia ∙ cong (fst i) (sym sa ∙ IsGroupHom.pres1 (snd s))
          ∙ IsGroupHom.pres1 (snd i))
      convert a ia (Bool.false , sa) = inr (sym ia ∙ cong (fst i) (sym sa) ∙ sym double)

    subtract-restore : (x : fst B) → x ≡ B._+_ (B._+_ x (B.- b)) b
    subtract-restore x = sym
      (sym (B.+Assoc x (B.- b) b) ∙ cong (B._+_ x) (B.+InvL b) ∙ B.+IdR x)

    cases : (x : fst B) → PT.∥ FourCases B b x ∥₁
    cases x with MA.Bool-cases (fst (fst eC) (fst q x))
    ... | inl p = PT.map
      (λ { (inl z) → inl z ; (inr z) → inr (inr (inl z)) })
      (kernel-cases x (equiv-reflect-zero eC (fst q x) p))
    ... | inr p = PT.map convert (kernel-cases (B._+_ x (B.- b)) zero)
      where
      same : fst q x ≡ fst q b
      same = sym (retEq (fst eC) (fst q x)) ∙ cong (invEq (fst eC)) p ∙ sym qb
      zero : fst q (B._+_ x (B.- b)) ≡ C.1g
      zero = IsGroupHom.pres· (snd q) x (B.- b)
        ∙ cong₂ C._·_ same (IsGroupHom.presinv (snd q) b)
        ∙ C.·InvR (fst q b)
      convert : (B._+_ x (B.- b) ≡ B.0g)
        ⊎ (B._+_ x (B.- b) ≡ ℕ-multiple B 2 b) → FourCases B b x
      convert (inl z) = inr (inl
        (subtract-restore x ∙ cong (B._+ b) z ∙ B.+IdL b))
      convert (inr z) = inr (inr (inr
        (subtract-restore x ∙ cong (B._+ b) z ∙ B.+Comm (ℕ-multiple B 2 b) b)))

opaque
  map-four-cases : (A B : AbGroup ℓ-zero) (h : AbGroupHom A B)
    (a x : fst A) → FourCases A a x → FourCases B (fst h a) (fst h x)
  map-four-cases A B h a x (inl p) = inl (cong (fst h) p ∙ IsGroupHom.pres1 (snd h))
  map-four-cases A B h a x (inr (inl p)) = inr (inl (cong (fst h) p))
  map-four-cases A B h a x (inr (inr (inl p))) = inr (inr (inl
    (cong (fst h) p ∙ hom-multiple {A = A} {B = B} h 2 a)))
  map-four-cases A B h a x (inr (inr (inr p))) = inr (inr (inr
    (cong (fst h) p ∙ hom-multiple {A = A} {B = B} h 3 a)))

MooreCyclicData : Type₀
MooreCyclicData = Σ[ v ∈ fst G ]
  (ℕ-multiple G 4 v ≡ AbGroupStr.0g (snd G)) ×
  (ℕ-multiple G 2 v ≡ β) ×
  ((x : fst G) → ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G)
    → PT.∥ FourCases G v x ∥₁)

opaque
  cyclic-from-lift : TwoM₄NonNull → (g : M₄∙ →∙ Asm.E∙) → Asm.GeneratorMap g
    → (b : π' 6 M₄∙) → fst (π'∘∙Hom 5 q∙) b ≡ ST.∣ η₅ ∣₂
    → fst Asm.π₆S⁴-from-Bool Bool.false ≡ ST.∣ η₄ ∘∙ η₅ ∣₂
    → MooreCyclicData
  cyclic-from-lift nonnull g gen b qb sa = fst h b ,
    (sym (hom-multiple {A = πAb 4 M₄∙} {B = G} h 4 b)
      ∙ cong (fst h) (Asm.π₆M₄-annihilated b) ∙ IsGroupHom.pres1 (snd h)) ,
    moore-double-β nonnull g gen b qb , all-cases
    where
    h : AbGroupHom (πAb 4 M₄∙) G
    h = Asm.moore-to-G g
    double : ℕ-multiple (πAb 4 M₄∙) 2 b
      ≡ fst (π'∘∙Hom 5 incl∙) (fst Asm.π₆S⁴-from-Bool Bool.false)
    double = cong (·π' 5 b) (GroupStr.·IdR (snd (π'Gr 5 M₄∙)) b)
      ∙ double-lift nonnull b qb ∙ cong (fst (π'∘∙Hom 5 incl∙)) (sym sa)
    module CE = CyclicExtension (πAb 4 (S₊∙ 4)) (πAb 4 M₄∙) (π'Gr 5 (S₊∙ 5))
      Asm.π₆S⁴-from-Bool Asm.π₆S⁴-from-Bool-surjective
      (π'∘∙Hom 5 incl∙) (π'∘∙Hom 5 q∙) moore-q-exact π₆S⁵-Bool
      b (qb ∙ η₅-is-generator nonnull) double
    all-cases : (x : fst G) → ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G)
      → PT.∥ FourCases G (fst h b) x ∥₁
    all-cases x four = PT.rec PT.squash₁
      (λ { (c , hc) → PT.map
        (λ p → subst (FourCases G (fst h b)) hc
          (map-four-cases (πAb 4 M₄∙) G h b c p)) (CE.cases c) })
      (Asm.four-torsion-in-image g gen x four)

  beta-zero-or-cyclic : TwoM₄NonNull
    → PT.∥ (β ≡ AbGroupStr.0g (snd G)) ⊎ MooreCyclicData ∥₁
  beta-zero-or-cyclic nonnull = PT.rec PT.squash₁
    (λ { (g , gen) → PT.rec PT.squash₁
      (λ { (b , qb) → PT.map (choose g gen b qb)
        (Asm.π₆S⁴-from-Bool-surjective ST.∣ η₄ ∘∙ η₅ ∣₂) })
      (moore-η₅-lift nonnull) }) Asm.generator-map-exists
    where
    choose : (g : M₄∙ →∙ Asm.E∙) (gen : Asm.GeneratorMap g)
      (b : π' 6 M₄∙) (qb : fst (π'∘∙Hom 5 q∙) b ≡ ST.∣ η₅ ∣₂)
      → Σ[ c ∈ Bool.Bool ] fst Asm.π₆S⁴-from-Bool c ≡ ST.∣ η₄ ∘∙ η₅ ∣₂
      → (β ≡ AbGroupStr.0g (snd G)) ⊎ MooreCyclicData
    choose g gen b qb (Bool.false , sa) = inr (cyclic-from-lift nonnull g gen b qb sa)
    choose g gen b qb (Bool.true , sa) = inl
      (sym (moore-composition-η g gen (η₄ ∘∙ η₅))
        ∙ cong (fst χ) (sym sa ∙ IsGroupHom.pres1 (snd Asm.π₆S⁴-from-Bool))
        ∙ IsGroupHom.pres1 (snd χ))
      where
      χ : AbGroupHom (πAb 4 (S₊∙ 4)) G
      χ = compGroupHom (π'∘∙Hom 5 incl∙) (Asm.moore-to-G g)

module PrimaryParity (A : AbGroup ℓ-zero)
  (twelve : (x : fst A) → ℕ-multiple A 12 x ≡ AbGroupStr.0g (snd A)) where
  private
    module A = AbGroupStr (snd A)
    module P = Primary A twelve
    module M = Multiples A
  opaque
    two-part-even→even : (κ h : fst A) → P.two-part κ ≡ M.mul 2 h
      → Σ[ k ∈ fst A ] κ ≡ M.mul 2 k
    two-part-even→even κ h p = A._+_ h (M.mul 2 (P.three-part κ)) ,
      sym (P.decomposition κ)
        ∙ cong₂ A._+_ p (sym (P.three-torsion-four (P.three-part κ) (P.three-part-three κ)))
        ∙ cong (A._+_ (M.mul 2 h)) (M.mul-compose 2 2 (P.three-part κ))
        ∙ sym (IsGroupHom.pres· (snd (multₗHom A (pos 2))) h (M.mul 2 (P.three-part κ)))

    double-three : (v : fst A) → M.mul 4 v ≡ A.0g
      → M.mul 2 (M.mul 3 v) ≡ M.mul 2 v
    double-three v four = sym (M.mul-compose 2 3 v)
      ∙ M.mul-add 2 4 v ∙ cong (A._+_ (M.mul 2 v)) four ∙ A.+IdR (M.mul 2 v)

    odd-cyclic-double : (v x b : fst A)
      → M.mul 4 v ≡ A.0g → M.mul 2 v ≡ b
      → ((h : fst A) → x ≡ M.mul 2 h → Empty.⊥)
      → PT.∥ FourCases A v x ∥₁ → b ≡ M.mul 2 x
    odd-cyclic-double v x b four double not-even = PT.rec (A.is-set _ _) select
      where
      select : FourCases A v x → b ≡ M.mul 2 x
      select (inl p) = Empty.rec (not-even A.0g (p ∙ sym (M.mul-zero 2)))
      select (inr (inl p)) = sym double ∙ cong (M.mul 2) (sym p)
      select (inr (inr (inl p))) = Empty.rec (not-even v p)
      select (inr (inr (inr p))) = sym double ∙ sym (double-three v four)
        ∙ cong (M.mul 2) (sym p)

opaque
  S-excludes-even-two-part : WhiteheadSquareNotEven → (κ : fst G) (a : fst P₇)
    → w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (ℕ-multiple P₇ 2 a)
    → (h : fst G) → GPrimary.two-part κ ≡ ℕ-multiple G 2 h → Empty.⊥
  S-excludes-even-two-part S κ a split h even = S PT.∣ u ,
    split ∙ cong (λ x → AbGroupStr._+_ (snd P₇) (fst E₆ x) (ℕ-multiple P₇ 2 a)) (snd witness)
      ∙ cong (λ y → AbGroupStr._+_ (snd P₇) y (ℕ-multiple P₇ 2 a))
          (hom-multiple {A = G} {B = P₇} E₆ 2 (fst witness))
      ∙ sym (IsGroupHom.pres· (snd (multₗHom P₇ (pos 2))) (fst E₆ (fst witness)) a)
      ∙ cong (AbGroupStr._+_ (snd P₇) u) (AbGroupStr.+IdR (snd P₇) u) ∣₁
    where
    witness : Σ[ k ∈ fst G ] κ ≡ ℕ-multiple G 2 k
    witness = PrimaryParity.two-part-even→even G twelve-annihilates κ h even
    u : fst P₇
    u = AbGroupStr._+_ (snd P₇) (fst E₆ (fst witness)) a

-- The only external inputs are the three requested propositions. They
-- are module parameters, not postulates; S remains the genuine theorem
-- hypothesis. In the cyclic branch, the order-four calculation makes
-- the paper's possible sign on 2κ₂ immaterial: -2v = 2v.
module WithInputs
  (hopf-one : HopfOne)
  (twoM₄-nonnull : TwoM₄NonNull)
  (hopfCube-desusp : HopfCube-desusp) where
  opaque
    eta3-from-S : WhiteheadSquareNotEven → Eta3Divisible
    eta3-from-S S = PT.rec PT.squash₁ choose (beta-zero-or-cyclic twoM₄-nonnull)
      where
      cyclic : MooreCyclicData → Eta3Divisible
      cyclic (v , four , double , cases) = PT.rec PT.squash₁ finish hopf-splitting
        where
        finish : Σ[ κ ∈ fst G ] Σ[ m ∈ ℤ ]
          w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (m ℤ[ π'Gr 6 (S₊∙ 4) ]· ν₄)
          → Eta3Divisible
        finish (κ , m , split) = eta3-from-two-equations hopfCube-desusp κ
          (AbGroupStr.-_ (snd R₈) (fst E₇ (fst even-split)))
          (PrimaryParity.odd-cyclic-double G twelve-annihilates
            v (GPrimary.two-part κ) β four double
            (S-excludes-even-two-part S κ (fst even-split) (snd even-split))
            (cases (GPrimary.two-part κ) (GPrimary.two-part-four κ)))
          (split-suspension-double κ (fst even-split) (snd even-split))
          where
          even-split : Σ[ a ∈ fst P₇ ]
            w ≡ AbGroupStr._+_ (snd P₇) (fst E₆ κ) (ℕ-multiple P₇ 2 a)
          even-split = hopf-split-even hopf-one κ m split
      choose : (β ≡ AbGroupStr.0g (snd G)) ⊎ MooreCyclicData → Eta3Divisible
      choose (inl zero) = eta3-zero hopfCube-desusp zero
      choose (inr cyclic-data) = cyclic cyclic-data

    assoc-from-S : WhiteheadSquareNotEven → PT.∥ TotalAssoc ∥₁
    assoc-from-S S = assoc-from-eta3 (eta3-from-S S)

-- Uncurried module exports in the argument order requested in the brief.
eta3-from-S : HopfOne → TwoM₄NonNull → HopfCube-desusp
  → WhiteheadSquareNotEven → Eta3Divisible
eta3-from-S = WithInputs.eta3-from-S

assoc-from-S : HopfOne → TwoM₄NonNull → HopfCube-desusp
  → WhiteheadSquareNotEven → PT.∥ TotalAssoc ∥₁
assoc-from-S = WithInputs.assoc-from-S
