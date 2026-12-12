{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.TripleJoinBase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Path using (symIso)
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.Data.Unit using (Unit; tt; isContrUnit; isContr→≃Unit)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Pushout as PO
open import Cubical.HITs.Susp.Base
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
import Geometry.TotalPathJoin as TP

-- The connectivity indices here are cubical h-level indices (classical + 2).
join-connected : {A B : Type} (m n : ℕ) → isConnected m A → isConnected n B
  → isConnected (m + n) (Jn.join A B)
join-connected {A} {B} m n ca cb = isConnectedFun→isConnected (m + n)
  (isConnectedComp (λ _ → tt) (Jn.join→ (λ (_ : A) → tt) (idfun B)) (m + n)
    (isEquiv→isConnected _ (isContr→≃Unit (Jn.isContrJoinL isContrUnit) .snd) (m + n))
    (joinConnected m n (isConnected→isConnectedFun m ca) cb))

module Finite (X : Type) (o : X) where
  P : X → Type
  P x = o ≡ x
  G = P o
  D : X → Type
  D x = Jn.join (P x) (P x)
  -- Path factor first so that the contracted endpoint is the cone point
  -- in Cubical's cofib (Pushout const attaching-map).
  T : X → Type
  T x = Jn.join (P x) (D x)
  J₃ = Σ X T
  module Flat = TP.TotalJoinPushout X P D

  -- The north vertex is indexed by the right multiplicand b (inverted
  -- path coordinate); the south vertex by the left multiplicand a.
  flipFirst = Jn.Iso→joinIso (symIso {a = o} {b = o}) (idIso {A = G})
  hopf : D o → Susp G
  hopf z = TP.fiberHopf X o o o (Iso.fun flipFirst z)

  on-meridian : (b a : G) → cong hopf (Jn.push b a) ≡ merid (a ∙ b)
  on-meridian b a = refl

  -- Contract the total path-space coordinate in the middle vertex of
  -- the span, retaining its actual inclusion into the double join.
  private
    insert : Iso (D o) Flat.Apex
    Iso.fun insert z = o , refl , z
    Iso.inv insert (x , p , z) = subst D (sym p) z
    Iso.ret insert z = substRefl {B = D} z
    Iso.sec insert (x , p , z) i = p i , (λ j → p (i ∧ j)) , subst-filler D (sym p) z (~ i)

    middle = isoToEquiv (compIso flipFirst insert)
    doubleE : Σ X D ≃ Susp G
    doubleE = TP.totalHopf X o o , TP.totalHopf-isEquiv X o o
    oneE : Unit ≃ Σ X P
    oneE = invEquiv (isContr→≃Unit (isContrSingl o))

    spanE : PO.cofib hopf ≃ PO.Pushout Flat.leftProjection Flat.rightProjection
    spanE = PO.pushoutEquiv (λ _ → tt) hopf Flat.leftProjection Flat.rightProjection
      middle oneE (invEquiv doubleE)
      (funExt λ z → isContrSingl o .snd (oneE .fst tt) ⁻¹)
      (funExt λ z → retEq doubleE (o , Iso.fun flipFirst z))
      where
      _⁻¹ = sym

  cofiber≃J₃ : PO.cofib hopf ≃ J₃
  cofiber≃J₃ = compEquiv spanE (isoToEquiv (invIso Flat.totalJoinIsoPushout))

  compare : PO.cofib hopf → X
  compare c = fst (cofiber≃J₃ .fst c)

  -- On the base of the cone this is the double-join projection, not
  -- merely some abstract map out of an equivalent space.
  compare-base : (s : Susp G) → compare (PO.inr s) ≡ fst (invEq doubleE s)
  compare-base s = refl

  -- The coordinate on the double path join has the inverse orientation
  -- of the usual suspension-loop counit. Keep this sign explicit; over
  -- F₂ it disappears only after applying the EM loop homomorphism.
  evaluation : Susp G → X
  evaluation north = o
  evaluation south = o
  evaluation (merid g i) = g (~ i)

  private
    total-projection : (z : Σ X D) → fst z ≡ evaluation (TP.totalHopf X o o z)
    total-projection (x , Jn.inl p) = sym p
    total-projection (x , Jn.inr q) = sym q
    total-projection (x , Jn.push p q i) j = hcomp
      (λ k → λ { (i = i0) → p (~ j)
                 ; (i = i1) → q (~ (k ∧ j))
                 ; (j = i0) → x
                 ; (j = i1) → compPath-filler' q (sym p) k (~ i) })
      (p (i ∨ ~ j))

  compare-base-evaluation : (s : Susp G) → compare (PO.inr s) ≡ evaluation s
  compare-base-evaluation s = total-projection (invEq doubleE s)
    ∙ cong evaluation (secEq doubleE s)

  module Connected (conn : isConnected 4 X) where
    fibers : (x : X) → isConnected 9 (T x)
    fibers x = join-connected 3 6 cx (join-connected 3 3 cx cx)
      where cx = isConnectedPath 3 conn o x

    comparison-connected : isConnectedFun 9 compare
    comparison-connected = isConnectedComp fst (cofiber≃J₃ .fst) 9
      (λ x → isConnectedRetractFromIso 9 (invIso (fiberProjIso X T x)) (fibers x))
      (isEquiv→isConnected _ (cofiber≃J₃ .snd) 9)

    pullback : (n : ℕ) → n ≤ 7 → coHom n ℤ/2 X ≃ coHom n ℤ/2 (PO.cofib hopf)
    pullback n le = isoToEquiv (ST.setTruncIso
      (elim.isIsoPrecompose compare (2 + n) (λ _ → EM ℤ/2 n , hLevelEM ℤ/2 n)
        (isConnectedFun≤ (2 + n) 9 compare (suc-≤-suc (suc-≤-suc le)) comparison-connected)))

    pullback-β : (n : ℕ) (le : n ≤ 7) (f : X → EM ℤ/2 n)
      → pullback n le .fst ST.∣ f ∣₂ ≡ ST.∣ f ∘ compare ∣₂
    pullback-β n le f = refl
