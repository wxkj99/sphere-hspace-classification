{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteModelConvergence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivFromIsContr)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit)
open import Cubical.Data.List.Base using ([])
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.StableRecognitionBorelLinear using (zeroF)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelCountdown as Countdown
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionBorelEmpty as EmptyBasis
import Hopf.StableRecognitionDerivedFinitePages as Geometry
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionPathPageConvergence as Convergence

-- The model and ACTUAL path-fibration page are both contractible at
-- page index D=Q+1 in positive total degree <=D.  Hence every specified
-- comparison function there is an equivalence, independently of the
-- unfinished multiplicative construction.  The (0,0) unit cell is not
-- included or erased; its comparison must be retained separately.
module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  D : ℕ
  D = suc Q
  private
    Base = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module M = Model.Model A.B.pool
    module G = Geometry.At (typ Base) (Path.At.Fiber Base) D
    module C = Convergence.At Base D

    empty-pool : Countdown.advance D A.B.pool ≡ []
    empty-pool = cong Countdown.next A.precise-terminal

    basis-iso : (p q : ℕ) → Iso
      (Graded.At.C.Basis (suc D) (Countdown.labels (suc D) (Countdown.advance D A.B.pool)) p q)
      (Σ[ u ∈ Unit ] ((zero ≡ p) × (zero ≡ q)))
    basis-iso p q = equivToIso (pathToEquiv (cong
      (λ es → Graded.At.C.Basis (suc D) (Countdown.labels (suc D) es) p q) empty-pool))

  source target : (p q : ℕ) → LeftModule Integral.ℤRing ℓ-zero
  source = M.page D
  target = G.page D

  source-positive : (p q : ℕ) → 0 < p + q → isContr (fst (source p q))
  source-positive p q nonzero = zeroF , λ v → sym (EmptyBasis.collapse impossible v)
    where
    impossible : Graded.At.C.Basis (suc D)
      (Countdown.labels (suc D) (Countdown.advance D A.B.pool)) p q → Empty.⊥
    impossible x = ¬-<-zero (subst (0 <_)
      (cong₂ _+_ (sym (fst grade)) (sym (snd grade))) nonzero)
      where grade = snd (Iso.fun (basis-iso p q) x)

  target-positive : (p q : ℕ) → p + q ≤ D → 0 < p + q
    → isContr (fst (target p q))
  target-positive = C.stable-triangle

  positive-equivalence : (p q : ℕ) (total : p + q ≤ D) (nonzero : 0 < p + q)
    (f : fst (source p q) → fst (target p q)) → isEquiv f
  positive-equivalence p q total nonzero f = isEquivFromIsContr f
    (source-positive p q nonzero) (target-positive p q total nonzero)
