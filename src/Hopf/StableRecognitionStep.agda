{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionStep where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; _+_; suc; +-suc; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Cubical.HITs.Join as Jn
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (isConnectedEM; Iso-EM-ΩEM+1; ΩEM+1-gen→EM-0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH)
open import LW.AdemAlgebra using (pull-add)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv; suspensionEquiv-formula)
open import Hopf.FiberComparison using (join-connectivity)
open import Hopf.LoopingAction using (τ; τ-raw; τ-pointed)
open import Hopf.GeometricAdemExtension using (plus)
import Hopf.AdemPresentation as A
import Hopf.RawCompatibility as RC
open import Hopf.StableRecognition using (K; ι)

-- Use Ganea at the map * → K(m+1). Its comparison has fibre
-- K(m) * K(m), so ΣK(m) detects the whole stable window, including
-- degree 2m. The direction of the meridian is fixed below.
module Comparison (m : ℕ) where
  Y = EM∙ ℤ/2 (suc m)
  f : (Unit , tt) →∙ Y
  f = (λ _ → Y .snd) , refl
  L = Iso-EM-ΩEM+1 {G = ℤ/2} m
  enc = Iso.fun L
  dec = Iso.inv L

  model : Iso (Susp (K m)) (Jn.fib-cofib f)
  Iso.fun model north = inr tt
  Iso.fun model south = inl tt
  Iso.fun model (merid x i) = push (tt , enc x) (~ i)
  Iso.inv model (inl _) = south
  Iso.inv model (inr _) = north
  Iso.inv model (push (_ , p) i) = merid (dec p) (~ i)
  Iso.sec model (inl _) = refl
  Iso.sec model (inr _) = refl
  Iso.sec model (push (_ , p) i) j = push (tt , Iso.sec L p j) i
  Iso.ret model north = refl
  Iso.ret model south = refl
  Iso.ret model (merid x i) j = merid (Iso.ret L x j) i

  cmp : Susp (K m) → K (suc m)
  cmp x = Jn.GaneaMap f (Iso.fun model x)
  bound = suc m + suc m

  opaque
    connected : isConnectedFun bound cmp
    connected = isConnectedComp (Jn.GaneaMap f) (Iso.fun model) bound conn
      (isEquiv→isConnected _ (isoToIsEquiv model) bound)
      where
      loops : isConnected (suc m) (Ω Y .fst)
      loops = isConnectedRetractFromIso (suc m) (invIso L) (isConnectedEM m)
      fib : isConnected (suc m) (fiber (f .fst) (Y .snd))
      fib = isConnectedRetract (suc m) snd (λ p → tt , p) (λ _ → refl) loops
      at-base : isConnected bound (Jn.GaneaFib f)
      at-base = isConnectedRetractFromIso bound (Jn.GaneaIso f)
        (join-connectivity (suc m) (suc m) fib loops)
      path : isConnected 2 (Y .fst)
      path = isConnectedSubtr 2 m (subst (λ n → isConnected n (Y .fst))
        (+-comm 2 m) (isConnectedEM (suc m)))
      conn : isConnectedFun bound (Jn.GaneaMap f)
      conn x = Tr.rec {n = 1} isPropIsContr
        (λ p → subst (λ z → isConnected bound (fiber (Jn.GaneaMap f) z)) p at-base)
        (isConnectedPath 1 path (Y .snd) x .fst)

    reflect : ∀ r → r < m → isEquiv (pullH (suc (m + r)) cmp)
    reflect r h = isoToIsEquiv (ST.setTruncIso (elim.isIsoPrecompose cmp (2 + t)
      (λ _ → EM ℤ/2 t , hLevelEM ℤ/2 t) (isConnectedFun≤ (2 + t) bound cmp le connected)))
      where
      t : ℕ
      t = suc (m + r)
      le : 2 + t ≤ bound
      le = suc-≤-suc (subst (_≤ m + suc m) (+-suc m (suc r) ∙ cong suc (+-suc m r))
        (≤-+ˡ {k = m} (suc-≤-suc h)))

    adj : ∀ n (a : H (suc n) (K (suc m)))
      → pullH (suc n) cmp a ≡ suspend-class n (pullH n enc (τ Y n a))
    adj n a = subst P (retEq equiv a)
      (ST.elim {B = λ z → P (ST.map fst z)} (λ _ → ST.isSetPathImplicit) rep (fst equiv a))
      where
      P : H (suc n) (K (suc m)) → Type
      P a = pullH (suc n) cmp a ≡ suspend-class n (pullH n enc (τ Y n a))
      equiv : H (suc n) (K (suc m)) ≃ E.coHomRed (suc n) ℤ/2 Y
      equiv = fst (E.coHom≅coHomRed n ℤ/2 Y)
      rep : (g : Y →∙ EM∙ ℤ/2 (suc n)) → P ST.∣ fst g ∣₂
      rep (g , p) = cong ST.∣_∣₂ (funExt {g = mid} λ where
        north → p
        south → p
        (merid x i) j → doubleCompPath-filler (sym p) (cong g (enc x)) p j i)
        ∙ cong ST.∣_∣₂ (funExt λ where
          north → refl
          south → refl
          (merid x i) j → Iso.sec (Iso-EM-ΩEM+1 {G = ℤ/2} n) (fst (Ω→ (g , p)) (enc x)) (~ j) i)
        ∙ cong (λ c → suspend-class n (pullH n enc c)) (sym (τ-pointed Y n (g , p)))
        where
        mid : Susp (K m) → EM ℤ/2 (suc n)
        mid north = EM∙ ℤ/2 (suc n) .snd
        mid south = EM∙ ℤ/2 (suc n) .snd
        mid (merid x i) = fst (Ω→ (g , p)) (enc x) i

    natural : ∀ n {r} (w : A.Raw r) (a : H n (Ω Y .fst))
      → RC.eval n w (pullH n enc a) ≡ pullH (n + r) enc (RC.eval n w a)
    natural n A.nul a = refl
    natural n (A.sq i) = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)
    natural n {r} (A.add u v) a = cong₂ (plus (n + r)) (natural n u a) (natural n v a)
      ∙ sym (pull-add (n + r) enc (RC.eval n u a) (RC.eval n v a))
    natural n (A.mul {i} {j} u v) a = cong (subst (λ t → H t (K m)) e)
      (cong (RC.eval (n + j) u) (natural n v a) ∙ natural (n + j) u (RC.eval n v a))
      ∙ substCommSlice (λ t → H t (Ω Y .fst)) (λ t → H t (K m)) (λ t → pullH t enc)
        e (RC.eval (n + j) u (RC.eval n v a))
      where
      e : (n + j) + i ≡ n + (i + j)
      e = sym (+-assoc n j i) ∙ cong (n +_) (+-comm j i)

    identity : pullH m enc (τ Y m (ι (suc m))) ≡ ι m
    identity = cong ST.∣_∣₂ (funExt λ x → ΩEM+1-gen→EM-0ₖ m (enc x) ∙ Iso.ret L x)

    commute : ∀ {r} (w : A.Raw r) →
      pullH (suc (m + r)) cmp (RC.eval (suc m) w (ι (suc m)))
      ≡ suspend-class (m + r) (RC.eval m w (ι m))
    commute {r} w = adj (m + r) (RC.eval (suc m) w (ι (suc m)))
      ∙ cong (suspend-class (m + r))
        (cong (pullH (m + r) enc) (τ-raw Y m w (ι (suc m)))
          ∙ sym (natural m w (τ Y m (ι (suc m)))) ∙ cong (RC.eval m w) identity)

module Stable (adem : RC.GeometricAdem) where
  ρ : ∀ m r → A.Op r → H (m + r) (K m)
  ρ m r = Q.rec ST.squash₂ (λ a → RC.eval m a (ι m)) (RC.respects-from-Adem adem m r (ι m))

  step : ∀ n r → r < suc n → isEquiv (ρ (suc n) r) → isEquiv (ρ (suc (suc n)) r)
  step n r range prev = lCancelIsEquiv (pullH _ cmp) (ρ (suc m) r)
    (subst isEquiv (sym (funExt triangle)) (compEquiv (ρ m r , prev) (fst (suspensionEquiv (n + r) (EM∙ ℤ/2 m))) .snd))
    (reflect r range)
    where
    m = suc n
    open Comparison m
    triangle : ∀ a → pullH (suc (m + r)) cmp (ρ (suc m) r a) ≡
      suspensionEquiv (n + r) (EM∙ ℤ/2 m) .fst .fst (ρ m r a)
    triangle = Q.elimProp (λ _ → ST.squash₂ _ _) λ w → commute w
      ∙ sym (suspensionEquiv-formula (n + r) (EM∙ ℤ/2 m) (RC.eval m w (ι m)))

  from-edge : ∀ r → isEquiv (ρ (suc r) r) → ∀ m → r < m → isEquiv (ρ m r)
  from-edge r init m (h , e) = subst (λ t → isEquiv (ρ t r)) e (go h)
    where
    go : ∀ h → isEquiv (ρ (h + suc r) r)
    go 0 = init
    go (suc h) = subst (λ t → isEquiv (ρ (suc t) r)) (sym (+-suc h r))
      (step (h + r) r (suc-≤-suc ≤SumRight)
        (subst (λ t → isEquiv (ρ t r)) (+-suc h r) (go h)))
