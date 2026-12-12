{-# OPTIONS --safe --lossy-unification #-}
module Sphere.EMDetect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties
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
open import Cubical.Homotopy.Group.Properties using (connectedFun→πEquiv)
open import Cubical.Homotopy.WhiteheadsLemma using (ΩEquiv→Equiv)
open import Cubical.Homotopy.EilenbergMacLane.Base as EM
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.HITs.EilenbergMacLane1 as EM₁ using (EM₁; embase; emloop; rec')
open import Cubical.HITs.Susp as Susp
open import Cubical.HITs.Truncation as TR using
  (hLevelTrunc; hLevelTrunc∙; ∣_∣ₕ; isOfHLevelTrunc; truncOfTruncIso;
   setTruncTrunc2Iso)
import Cubical.HITs.SetTruncation as ST
open ST using (∥_∥₂; ∣_∣₂; squash₂)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)

private
  variable ℓ : Level

-- πGr r X is π_{r+1}(X). Thus P n X is π_{n+2}(X).
P : (n : ℕ) (X : Pointed ℓ) → AbGroup ℓ
P n X = Group→AbGroup (πGr (suc n) X) (π-comm n)

opaque
  connected₂ : {A : Type ℓ} (n : ℕ)
    → isConnected (2 + n) A → isConnected 2 A
  connected₂ {A = A} n c =
    isConnectedSubtr 2 n (subst (λ r → isConnected r A) (+-comm 2 n) c)

  connected-setTrunc : {A : Type ℓ}
    → isConnected 2 A → isContr ∥ A ∥₂
  connected-setTrunc = isOfHLevelRetractFromIso 0 setTruncTrunc2Iso

  -- The one-loop form of Whitehead, with connectedness supplying π₀.
  EM-loopWhitehead : (G : AbGroup ℓ) (n : ℕ) {Y : Type ℓ}
    → isConnected 2 Y → (f : EM G (suc n) → Y)
    → isEquiv (fst (Ω→ {A = EM∙ G (suc n)} (f , refl)))
    → isEquiv f
  EM-loopWhitehead G n c f e = ΩEquiv→Equiv f
    (isEquivFromIsContr (ST.map f)
      (connected-setTrunc (connected₂ n (isConnectedEM {G' = G} (suc n))))
      (connected-setTrunc c))
    (EM→Prop G n (λ _ → isPropIsEquiv _) e)

  -- Removing set truncation from the loops of a groupoid is a group iso.
  groupoid-loops : (Y : Pointed ℓ) (h : isGroupoid (typ Y))
    → GroupIso (πGr 0 Y) (hGroupoidπ₁ (typ Y , h) (pt Y))
  groupoid-loops Y h .fst = ST.setTruncIdempotentIso (h (pt Y) (pt Y))
  groupoid-loops Y h .snd = makeIsGroupHom
    (ST.elim2 (λ _ _ → isProp→isSet (h (pt Y) (pt Y) _ _))
      (λ _ _ → refl))

-- Base of the delooping induction: exactly EM₁ recursion on the loop hom.
module Recognition₁ (G : AbGroup ℓ) (Y : Pointed ℓ)
  (c : isConnected 2 (typ Y)) (h : isGroupoid (typ Y))
  (e : GroupIso (AbGroup→Group G) (πGr 0 Y)) where

  private
    loopIso = compGroupIso e (groupoid-loops Y h)
    loopHom = GroupIso→GroupHom loopIso

  map₁ : EM G 1 → typ Y
  map₁ = EM₁.rec' (AbGroup→Group G) h (pt Y)
    (fst loopHom) (IsGroupHom.pres· (snd loopHom))

  opaque
    loop-equiv : isEquiv (fst (Ω→ {A = EM∙ G 1} (map₁ , refl)))
    loop-equiv = subst isEquiv (sym (funExt β))
      (snd (compEquiv (isoToEquiv (ΩEM₁Iso (AbGroup→Group G)))
        (isoToEquiv (fst loopIso))))
      where
      β : (p : typ (Ω (EM∙ G 1)))
        → fst (Ω→ (map₁ , refl)) p
         ≡ Iso.fun (fst loopIso) (Iso.fun (ΩEM₁Iso (AbGroup→Group G)) p)
      β p = sym (rUnit (cong map₁ p))
        ∙ cong (cong map₁) (sym (Iso.ret (ΩEM₁Iso (AbGroup→Group G)) p))

    equiv₁ : EM∙ G 1 ≃∙ Y
    equiv₁ = (map₁ , EM-loopWhitehead G 0 c map₁ loop-equiv) , refl

raw-point : (G : AbGroup ℓ) (n : ℕ)
  → EM-raw→EM G n (ptEM-raw {n = n} {G = G}) ≡ 0ₖ {G = G} n
raw-point G zero = refl
raw-point G (suc zero) = refl
raw-point G (suc (suc n)) = refl

raw-inclusion : (G : AbGroup ℓ) (n : ℕ) → EM-raw∙ G n →∙ EM∙ G n
raw-inclusion G n = EM-raw→EM G n , raw-point G n

-- Suspension adjunction followed by truncation recursion. The library's
-- EM suspends EM-raw, not the preceding truncated EM.
module Deloop (G : AbGroup ℓ) (n : ℕ) (Y : Pointed ℓ)
  (h : isOfHLevel (4 + n) (typ Y))
  (v : EM∙ G (suc n) →∙ Ω Y) where

  private
    adj : Susp∙ (EM-raw G (suc n)) →∙ Y
    adj = toΩ→fromSusp (v ∘∙ raw-inclusion G (suc n))

  lift-map : EM G (2 + n) → typ Y
  lift-map = TR.rec h (fst adj)

  lift-map∙ : EM∙ G (2 + n) →∙ Y
  lift-map∙ = lift-map , refl

  opaque
    loop-β : (x : EM G (suc n))
      → fst (Ω→ lift-map∙) (EM→ΩEM+1 {G = G} (suc n) x) ≡ fst v x
    loop-β = EM.elim (suc n)
      (λ _ → isOfHLevelPath (3 + n)
        (isOfHLevelPath' (3 + n) h (pt Y) (pt Y)) _ _)
      (λ a → cong (fst (Ω→ lift-map∙))
          (EM→ΩEM+1∘EM-raw→EM {G = G} n a)
        ∙ funExt⁻ (cong fst (Iso.ret ΩSuspAdjointIso
            (v ∘∙ raw-inclusion G (suc n)))) a)

    lift-equiv : isConnected 2 (typ Y) → isEquiv (fst v)
      → isEquiv lift-map
    lift-equiv c ev = EM-loopWhitehead G (suc n) c lift-map
      (subst isEquiv (funExt β)
        (snd (compEquiv (invEquiv (EM≃ΩEM+1 {G = G} (suc n)))
          (fst v , ev))))
      where
      β : (p : typ (Ω (EM∙ G (2 + n))))
        → fst v (ΩEM+1→EM {G = G} (suc n) p)
         ≡ fst (Ω→ lift-map∙) p
      β p = sym (loop-β (ΩEM+1→EM {G = G} (suc n) p))
        ∙ cong (fst (Ω→ lift-map∙))
            (Iso.sec (Iso-EM-ΩEM+1 {G = G} (suc n)) p)

-- At each stage Whitehead is applied to the just-constructed suspension
-- map. No comparison of all the other homotopy groups is needed.
opaque
  recognise : (G : AbGroup ℓ) (n : ℕ) (Y : Pointed ℓ)
    → isConnected (2 + n) (typ Y)
    → isOfHLevel (3 + n) (typ Y)
    → GroupIso (AbGroup→Group G) (πGr n Y)
    → EM∙ G (suc n) ≃∙ Y
  recognise G zero Y c h e = Recognition₁.equiv₁ G Y c h e
  recognise G (suc n) Y c h e =
    (Deloop.lift-map G n Y h (≃∙map v)
    , Deloop.lift-equiv G n Y h (≃∙map v)
        (connected₂ (suc n) c) (snd (fst v))) , refl
    where
    v : EM∙ G (suc n) ≃∙ Ω Y
    v = recognise G n (Ω Y)
      (isConnectedPath (2 + n) c (pt Y) (pt Y))
      (isOfHLevelPath' (3 + n) h (pt Y) (pt Y))
      (compGroupIso e (invGroupIso (GrIso-πΩ-π n)))

-- The canonical coefficient identification, iterating EM ≃ ΩEM and
-- finally ΩEM₁ ≃ G. The degree of πGr n here is n+1.
opaque
  EM-π-canonical : (G : AbGroup ℓ) (n : ℕ)
    → GroupIso (πGr n (EM∙ G (suc n))) (AbGroup→Group G)
  EM-π-canonical G zero = compGroupIso
    (groupoid-loops (EM∙ G 1) (hLevelEM G 1))
    (ΩEM₁Iso (AbGroup→Group G)
      , makeIsGroupHom (ΩEM+1→EM-hom {G = G} 0))
  EM-π-canonical G (suc n) = compGroupIso
    (invGroupIso (GrIso-πΩ-π {A = EM∙ G (2 + n)} n))
    (compGroupIso
      (GroupEquiv→GroupIso
        (πIso (invEquiv∙ (EM≃ΩEM+1 {G = G} (suc n)
          , EM→ΩEM+1-0ₖ {G = G} (suc n))) n))
      (EM-π-canonical G n))

  -- Truncation's dependent eliminator supplies a section of every
  -- restriction map into truncated families, hence connectivity.
  truncation-connected : (n : ℕ) (A : Type ℓ)
    → isConnectedFun (suc n) (∣_∣ₕ {A = A} {n = suc n})
  truncation-connected n A =
    elim.isConnectedPrecompose ∣_∣ₕ (suc n)
      (λ Q → TR.elim (λ x → snd (Q x)) , λ _ → refl)

-- Natural-number multiple in an abelian group: 0·x=0, (suc k)·x=x+k·x.
ℕ-multiple : (A : AbGroup ℓ) → ℕ → fst A → fst A
ℕ-multiple A zero x = AbGroupStr.0g (snd A)
ℕ-multiple A (suc k) x = AbGroupStr._+_ (snd A) x (ℕ-multiple A k x)

Annihilated : (A : AbGroup ℓ) → ℕ → Type ℓ
Annihilated A k = (x : fst A) → ℕ-multiple A k x ≡ AbGroupStr.0g (snd A)

opaque
  hom-multiple : ∀ {ℓ ℓ'} {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (f : AbGroupHom A B) (k : ℕ) (x : fst A)
    → fst f (ℕ-multiple A k x) ≡ ℕ-multiple B k (fst f x)
  hom-multiple f zero x = IsGroupHom.pres1 (snd f)
  hom-multiple {A = A} {B = B} f (suc k) x =
    IsGroupHom.pres· (snd f) x (ℕ-multiple A k x)
    ∙ cong (AbGroupStr._+_ (snd B) (fst f x)) (hom-multiple f k x)

  annihilated-image : ∀ {ℓ ℓ'} {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (f : AbGroupHom A B) (k : ℕ) → Annihilated A k
    → (x : fst A)
    → ℕ-multiple B k (fst f x) ≡ AbGroupStr.0g (snd B)
  annihilated-image f k h x = sym (hom-multiple f k x)
    ∙ cong (fst f) (h x) ∙ IsGroupHom.pres1 (snd f)

  annihilated-equiv : ∀ {ℓ ℓ'} {A : AbGroup ℓ} {B : AbGroup ℓ'}
    → AbGroupEquiv A B → (k : ℕ) → Annihilated A k → Annihilated B k
  annihilated-equiv {B = B} e k h y =
    subst (λ z → ℕ-multiple B k z ≡ AbGroupStr.0g (snd B))
      (secEq (fst e) y)
      (annihilated-image (GroupEquiv→GroupHom e) k h (invEq (fst e) y))

  coHom-truncation : (G : AbGroup ℓ) (d : ℕ) (A : Type ℓ)
    → AbGroupEquiv (coHomGr d G (hLevelTrunc (2 + d) A)) (coHomGr d G A)
  coHom-truncation G d A .fst = isoToEquiv
    (ST.setTruncIso (TR.univTrunc (2 + d) {B = EM G d , hLevelEM G d}))
  coHom-truncation G d A .snd = snd (coHomHom {G = G} d ∣_∣ₕ)

  -- Evaluation on spheres is additive because coHomHom is a group hom.
  -- Hⁿ[Sⁿ,G]≅G packages precisely the iterated EM loop computation.
  -- This avoids reproving the pointwise-sum/Eckmann--Hilton calculation.
  EM-self-detects : (G : AbGroup ℓ) (n k : ℕ)
    → Annihilated (coHomGr (suc n) G (EM G (suc n))) k
    → Annihilated G k
  EM-self-detects G n k h =
    annihilated-equiv (Hⁿ[Sⁿ,G]≅G G n) k sphere-torsion
    where
    sphere-torsion : Annihilated (coHomGr (suc n) G (S₊ (suc n))) k
    sphere-torsion = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
      (λ f → annihilated-image (coHomHom {G = G} (suc n) f) k h
        ∣ idfun (EM G (suc n)) ∣₂)

module Detection (n : ℕ) (X : Pointed ℓ)
  (connectedX : isConnected (3 + n) (typ X)) where

  T : Pointed ℓ
  T = hLevelTrunc∙ (4 + n) X

  η : X →∙ T
  η = ∣_∣ₕ , refl

  opaque
    connectedT : isConnected (3 + n) (typ T)
    connectedT = isOfHLevelRetractFromIso 0
      (invIso (truncOfTruncIso (3 + n) 1)) connectedX

    EM≃T : EM∙ (P n X) (2 + n) ≃∙ T
    EM≃T = recognise (P n X) (suc n) T connectedT
      (isOfHLevelTrunc (4 + n)) (πTruncGroupIso (suc n))

  detect-map : X →∙ EM∙ (P n X) (2 + n)
  detect-map = ≃∙map (invEquiv∙ EM≃T) ∘∙ η

  opaque
    detect-map-connected : isConnectedFun (4 + n) (fst detect-map)
    detect-map-connected = isConnectedComp (invEq (fst EM≃T)) (fst η) (4 + n)
      (isEquiv→isConnected (invEq (fst EM≃T)) (snd (invEquiv (fst EM≃T))) (4 + n))
      (truncation-connected (3 + n) (typ X))

    detect-π-iso : GroupEquiv (πGr (suc n) X)
      (πGr (suc n) (EM∙ (P n X) (2 + n)))
    detect-π-iso = connectedFun→πEquiv (suc n) detect-map detect-map-connected

    -- The accepted invertible-map variant, not a claim of normalization
    -- to the identity automorphism of P.
    detect-class : Σ[ t ∈ (X →∙ EM∙ (P n X) (2 + n)) ]
      isEquiv (λ g → Iso.fun (fst (EM-π-canonical (P n X) (suc n)))
        (fst (πHom (suc n) t) g))
    detect-class = detect-map , snd (compEquiv (fst detect-π-iso)
      (isoToEquiv (fst (EM-π-canonical (P n X) (suc n)))))

    -- Restriction along η is a cohomology iso in degree n+2. Transport
    -- across EM≃T then reduces torsion detection to the identity of EM.
    detect-torsion : (k : ℕ)
      → Annihilated (coHomGr (2 + n) (P n X) (typ X)) k
      → Annihilated (P n X) k
    detect-torsion k h = EM-self-detects (P n X) (suc n) k
      (annihilated-equiv
        (coHomEquiv {G = P n X} (2 + n) (equivToIso (fst EM≃T))) k
        (annihilated-equiv (invGroupEquiv (coHom-truncation (P n X) (2 + n) (typ X))) k h))

open Detection public using
  (detect-map; detect-π-iso; detect-class; detect-torsion)
