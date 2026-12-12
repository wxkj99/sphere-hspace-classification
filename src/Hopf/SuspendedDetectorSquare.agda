{-# OPTIONS --safe --lossy-unification #-}
module Hopf.SuspendedDetectorSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order using (_≤_; ≤-trans; ≤-suc; ≤-refl)
open import Cubical.HITs.Susp.Base using (Susp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom≅coHomRed)
open import Sphere.WhiteheadSquareAxioms using (suspend-class; suspend-forget)
open import Sphere.NatLemmas using (+'-suc')
open import LW.CohBase using (H; SqH)
open import LW.StableOperation using (Sq∙)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
import LW.StableStability as LW
open import Hopf.LocalSquares using (pointedSquare-in-range)
open import Hopf.SquareStability using (sqClass)
open import Hopf.LoopingAction using (Gr; tag; untag; tag-cast)

module _ where
  native : ∀ {X : Type} m r (p : r ≤ m) (x : H m X) →
    tag (m + r) (sqClass m r x) ≡ tag (r +' m) (SqH m r p x)
  native {X} m r p x = cong (apply (m + r)) (pointedSquare-in-range r m p)
    ∙ λ i → apply (e (~ i)) (subst-filler (λ d → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d) e (Sq∙ m r p) (~ i))
    where
    e = +'≡+ r m ∙ +-comm r m
    apply : (d : ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 d → Gr X
    apply d f = tag d (ST.map (λ z a → fst f (z a)) x)

  raise : ∀ {X : Type} → Gr X → Gr (Susp X)
  raise (n , a) = tag (suc n) (suspend-class n a)

-- The native stability path uses r +' n, whereas the primary fiber uses
-- n + r. Forget the paths, but not the degrees, by working in graded H.
opaque
  suspend-square : ∀ k r (p : r ≤ suc k) (Z : Pointed₀) (x : H (suc k) (typ Z)) →
    sqClass (suc (suc k)) r (suspend-class (suc k) x) ≡ suspend-class (suc k + r) (sqClass (suc k) r x)
  suspend-square k r p Z x = untag _ (native (suc n) r q (suspend-class n x)
    ∙ cong (tag _) stable ∙ tag-cast (+'-suc' r n) _ ∙ cong raise (sym (native n r p x)))
    where
    n : ℕ
    n = suc k
    q : r ≤ suc n
    q = ≤-trans p (≤-suc ≤-refl)
    module Co = Cubical.Cohomology.EilenbergMacLane.Base
    E : Cubical.Foundations.Equiv._≃_ (H n (typ Z)) (Co.coHomRed n ℤ/2 Z)
    E = fst (coHom≅coHomRed k ℤ/2 Z)
    stable : SqH (suc n) r q (suspend-class n x) ≡
      subst (λ d → H d (Susp (typ Z))) (+'-suc' r n) (suspend-class (r +' n) (SqH n r p x))
    stable = cong (SqH (suc n) r q)
      (cong (suspend-class n) (sym (retEq E x)) ∙ suspend-forget n Z (fst E x))
      ∙ LW.stable SqH-zero-deg1 n r p Z (fst E x)
      ∙ cong (λ a → subst (λ d → H d (Susp (typ Z))) (+'-suc' r n) (suspend-class (r +' n) (SqH n r p a))) (retEq E x)
