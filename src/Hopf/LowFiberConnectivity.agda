module Hopf.LowFiberConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.HITs.SetTruncation as ST
import Hopf.PrimaryFiber as S
import Hopf.FiberComparison as C
open import Hopf.Dimensions using (pow2; pow2-positive)

-- The simultaneous fiber is (m-1)-connected. This uses connectivity of
-- the actual finite product of targets, including its Sq^1 coordinate.
-- No recognition theorem for its positive cohomology is needed here.
opaque
  targets-connected : (j m : ℕ) → isConnected (2 + m) (S.B j m)
  targets-connected j m = C.finite-target-connected (2 + m) j _ λ l →
    C.lower-connectivity (suc-≤-suc (weight-bound l))
      (isConnectedEM {G' = ℤ/2} (m + pow2 l))
    where
    weight-bound : (l : ℕ) → suc m ≤ m + pow2 l
    weight-bound l = subst (_≤ m + pow2 l)
      (+-suc m zero ∙ cong suc (+-zero m)) (≤-+-≤ ≤-refl (pow2-positive l))

  primary-connected : (j m : ℕ) → isConnectedFun (suc m) (S.primary j m)
  primary-connected j m = isConnectedFunCancel' (S.primary j m)
    (λ _ → tt) (suc m)
    (isConnected→isConnectedFun (2 + m) (targets-connected j m))
    (isConnected→isConnectedFun (suc m) (isConnectedEM {G' = ℤ/2} m))

  fiber-connected : (j m : ℕ) → isConnected (suc m) (S.F j m)
  fiber-connected j m = primary-connected j m (S.b₀ j m)

-- The lower rows in a finite Künneth decomposition consequently vanish.
-- State the equality for each actual class, rather than assuming a
-- dimension table or selecting a basis below the first nonzero degree.
opaque
  below-bottom : (j m r : ℕ) → suc r < m
    → (x : S.H (suc r) (S.F j m)) → x ≡ E.0ₕ (suc r) {G = ℤ/2}
  below-bottom j m r bound = E.coHomPointedElim r (S.f₀ j m)
    (λ _ → ST.squash₂ _ _) λ f based → cong ST.∣_∣₂ (funExt (null f based))
    where
    n : ℕ
    n = suc r
    X : Type
    X = S.F j m
    point : Unit → X
    point _ = S.f₀ j m
    connected : isConnectedFun (suc n) point
    connected = isConnectedFun≤ (suc n) m point bound
      (isConnectedPoint m (fiber-connected j m) (S.f₀ j m))
    null : (f : X → S.K n) → f (S.f₀ j m) ≡ 0ₖ {G = ℤ/2} n
      → (x : X) → f x ≡ 0ₖ {G = ℤ/2} n
    null f p = Iso.inv (elim.isIsoPrecompose point (suc n)
      (λ x → (f x ≡ 0ₖ {G = ℤ/2} n) ,
        isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _) connected) (λ _ → p)
