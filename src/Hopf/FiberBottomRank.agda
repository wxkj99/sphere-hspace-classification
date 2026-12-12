{-# OPTIONS --lossy-unification #-}
module Hopf.FiberBottomRank where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.HITs.Pushout.Base using (cofib)
import Hopf.PrimaryFiber as S
import Hopf.AdemPresentation as A
open import Hopf.ActionLaws using (zeroH; zero-cast)
import Hopf.FiberComparison as Comparison
import Hopf.FiberExactness as Exact
import Hopf.FiberBottomConnecting as Connecting
import Hopf.FiberBottomCoordinate as Coordinate
import Hopf.FiberBottomRecognition as Recognition

module At (j k : ℕ) where
  m : ℕ
  m = 2 + k
  private
    a : EM∙ ℤ/2 m →∙ (S.B j m , S.b₀ j m)
    a = S.primary j m , S.primary₀ j m
    X : Type
    X = S.F j m
    ΩB : Type
    ΩB = S.ΩB j m
    module C = Comparison.EMComparison j m a
    module D = Coordinate.At j m
    module T = Connecting.At (EM∙ ℤ/2 m) (S.B j m , S.b₀ j m) a m
    module Previous = Connecting.At (EM∙ ℤ/2 m) (S.B j m , S.b₀ j m) a (suc k)
    loop-class : S.H m ΩB
    loop-class = T.Representative.looped D.β
    base-class : S.H (suc m) (S.K m)
    base-class = ST.∣ (λ x → D.β .fst (S.primary j m x)) ∣₂
    next-bound : 2 + suc m ≤ suc (m + m)
    next-bound = suc-≤-suc (≤-+-≤ (suc-≤-suc (suc-≤-suc zero-≤)) ≤-refl)
    bottom-bound : 2 + m ≤ suc (m + m)
    bottom-bound = ≤-trans ≤-sucℕ next-bound

    opaque
      compare-next : isEquiv (S.pull (suc m) C.compare)
      compare-next = Exact.comparison-isomorphism (suc m) C.compare
        (C.at-degree (suc m) next-bound zero-<suc)
      compare-bottom : isEquiv (S.pull m C.compare)
      compare-bottom = Exact.comparison-isomorphism m C.compare
        (C.at-degree m bottom-bound zero-<suc)
      head-detects : isEquiv (S.pull m D.head)
      head-detects = Exact.comparison-isomorphism m D.head D.head-connected

    base-class-formula : base-class ≡ subst (λ n → S.H n (S.K m))
      (sym D.degree) (S.rho m 1 (A.Sq 1))
    base-class-formula = sym (fromPathP
      (λ i → ST.∣ (λ x → subst-filler (λ n → D.B →∙ EM∙ ℤ/2 n)
        (sym D.degree) D.first i .fst (S.primary j m x)) ∣₂))

    opaque
      base-class-nonzero : ¬ (base-class ≡ zeroH (suc m))
      base-class-nonzero equality = Recognition.At.square-one-nonzero m zero-<suc
        (suc-≤-suc (suc-≤-suc zero-≤))
        (isoFunInjective (equivToIso (pathToEquiv
          (cong (λ n → S.H n (S.K m)) (sym D.degree)))) _ _
          (sym base-class-formula ∙ equality ∙ sym (zero-cast (sym D.degree))))

    opaque
      boundary-nonzero : ¬ (T.δ loop-class ≡ zeroH (suc m))
      boundary-nonzero equality = base-class-nonzero
        (isoFunInjective (equivToIso (_ , compare-next)) _ _
          (sym (T.Representative.connecting D.β) ∙ equality))

    opaque
      loop-rank : (x : S.H m ΩB) → (x ≡ zeroH m) ⊎ (x ≡ loop-class)
      loop-rank x = choose (Recognition.At.rank m zero-<suc y)
        where
        equiv : S.H m (S.K m) ≃ S.H m ΩB
        equiv = S.pull m D.head , head-detects
        y : S.H m (S.K m)
        y = invEq equiv x
        repr : S.pull m D.head y ≡ x
        repr = secEq equiv x
        choose : (y ≡ zeroH m) ⊎ (y ≡ S.ι m)
          → (x ≡ zeroH m) ⊎ (x ≡ loop-class)
        choose (inl z) = inl (sym repr ∙ cong (S.pull m D.head) z)
        choose (inr u) = inr (sym repr ∙ cong (S.pull m D.head) u)

  opaque
    restriction-zero : (x : S.H m X) → S.restrict j m m x ≡ zeroH m
    restriction-zero x = choose (loop-rank (S.restrict j m m x))
      where
      choose : (S.restrict j m m x ≡ zeroH m) ⊎ (S.restrict j m m x ≡ loop-class)
        → S.restrict j m m x ≡ zeroH m
      choose (inl z) = z
      choose (inr u) = Empty.rec (boundary-nonzero
        (cong T.δ (sym u) ∙ T.restriction-zero x))

  opaque
    u-nonzero : ¬ (S.u j m ≡ zeroH m)
    u-nonzero equality = PT.rec Empty.isProp⊥ contradict
      (Previous.M.Ker-i⊂Im-d (suc k) (S.pull m C.compare (S.ι m))
        (λ i → zeroH m , equality i))
      where
      contradict : Σ[ y ∈ S.H (suc k) ΩB ]
        (Previous.δ y ≡ S.pull m C.compare (S.ι m)) → Empty.⊥
      contradict (y , represents) = Recognition.At.nonzero m zero-<suc
        (isoFunInjective (equivToIso (_ , compare-bottom)) _ _
          (sym represents ∙ cong Previous.δ (D.below k ≤-refl y)
            ∙ IsGroupHom.pres1 (Previous.M.d (suc k) .snd)))

  opaque
    rank : (x : S.H m X) → (x ≡ zeroH m) ⊎ (x ≡ S.u j m)
    rank x = PT.rec proposition descend
      (Exact.kernel→image m (S.ell j m) C.compare
        (C.at-degree m bottom-bound zero-<suc) x (restriction-zero x))
      where
      proposition : isProp ((x ≡ zeroH m) ⊎ (x ≡ S.u j m))
      proposition = isProp⊎ (ST.squash₂ _ _) (ST.squash₂ _ _)
        (λ z u → u-nonzero (sym u ∙ z))
      descend : Σ[ y ∈ S.H m (S.K m) ] (S.pull m (S.p j m) y ≡ x)
        → (x ≡ zeroH m) ⊎ (x ≡ S.u j m)
      descend (y , represents) = choose (Recognition.At.rank m zero-<suc y)
        where
        choose : (y ≡ zeroH m) ⊎ (y ≡ S.ι m) → (x ≡ zeroH m) ⊎ (x ≡ S.u j m)
        choose (inl z) = inl (sym represents ∙ cong (S.pull m (S.p j m)) z)
        choose (inr u) = inr (sym represents ∙ cong (S.pull m (S.p j m)) u)

bottom-rank : (j m : ℕ) → 2 ≤ m → (x : S.H m (S.F j m))
  → (x ≡ zeroH m) ⊎ (x ≡ S.u j m)
bottom-rank j zero bad x = Empty.rec (¬-<-zero (≤-trans ≤-sucℕ bad))
bottom-rank j (suc zero) bad x = Empty.rec (¬-<-zero (pred-≤-pred bad))
bottom-rank j (suc (suc k)) high x = At.rank j k x
