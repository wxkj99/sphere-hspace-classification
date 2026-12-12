module Hopf.SecondaryUniqueness where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
import Hopf.AdemPresentation as Alg
import Hopf.LowIdeal as I
import Hopf.PrimaryFiber as S
import Hopf.ActionLaws as W
import Hopf.FiberComparison as FC
import Hopf.FiberExactness as FE
open import Hopf.Dimensions using (pow2)

module At (j m : ℕ) where
  X = S.F j m
  -- A dyadic operation at the right end vanishes by the paths built into
  -- the definition of F itself. Left factors preserve zero, and sums do too.
  killTerm : ∀ {r} (t : I.Terms (λ l → l ≤ j) r)
    → S.act m r (I.eval t) (S.u j m) ≡ W.zeroH (m + r)
  killTerm I.nil = refl
  killTerm (I.dyadic l lj) i = ST.∣ (λ x → x .snd i l lj) ∣₂
  killTerm {r} (I.plus a b) = W.act-add m r (I.eval a) (I.eval b) (S.u j m)
    ∙ cong₂ (W.plusH (m + r)) (killTerm a) (killTerm b) ∙ W.zero-plus (m + r)
  killTerm (I.left {i} {r} a b) = W.act-mul m i r a (I.eval b) (S.u j m)
    ∙ cong (subst (λ n → S.H n X) shift)
           (cong (S.act (m + r) i a) (killTerm b) ∙ W.act-zero {X} (m + r) i a)
    ∙ W.zero-cast {X} shift
    where
    shift = sym (+-assoc m r i) ∙ cong (m +_) (+-comm r i)

  -- A′ supplies only a merely existing primary operation. Both it and the
  -- low-ideal word witness are eliminated only in a cohomology equality.
  killBase : (r : ℕ) → 1 ≤ m → 0 < r → r < m → r < pow2 (suc j)
    → (θ : S.H (m + r) (S.K m)) → S.pull (m + r) (S.p j m) θ ≡ W.zeroH (m + r)
  killBase r mpos rpos stable low θ = PT.rec (ST.squash₂ _ _)
    (λ { (a , represents) → cong (S.pull (m + r) (S.p j m)) (sym represents)
      ∙ sym (W.act-pull m r a (S.p j m) (S.ι m))
      ∙ PT.rec (ST.squash₂ _ _)
           (λ { (t , h) → cong (λ op → S.act m r op (S.u j m)) (sym h) ∙ killTerm t })
           (I.low-ideal j r rpos low a) }) (S.A′ m r mpos stable θ)

  ExactAt : (t : ℕ) → Type
  ExactAt t = (η : S.H t X) → S.restrict j m t η ≡ W.zeroH t
    → PT.∥ Σ[ θ ∈ S.H t (S.K m) ] (S.pull t (S.p j m) θ ≡ η) ∥₁

  -- No characteristic-two subtraction calculation is needed here: the
  -- ordinary group lemma ker(f)=0 ⇒ f mono performs that step.
  same-from-exact : (q : ℕ) → 2 ≤ q → q ≤ pow2 (suc j) → q ≤ m
    → ExactAt (m + predℕ q) → (a b : S.H (m + predℕ q) X)
    → S.restrict j m (m + predℕ q) a ≡ S.restrict j m (m + predℕ q) b → a ≡ b
  same-from-exact zero qpos = Empty.rec (¬-<-zero qpos)
  same-from-exact (suc r) qpos low st exact a b = isInjective→isMono
    (E.coHomHom {G = ℤ/2} (m + r) (S.ell j m)) injective {x = a} {y = b}
    where
    injective : (η : S.H (m + r) X) → S.restrict j m (m + r) η ≡ W.zeroH (m + r) → η ≡ W.zeroH (m + r)
    injective η inKer = PT.rec (ST.squash₂ _ _)
      (λ { (θ , preimage) → sym preimage ∙ killBase r (≤-trans zero-<suc st)
                                          (pred-≤-pred qpos) st low θ }) (exact η inKer)

  module Comparison = FC.EMComparison j m (S.primary j m , S.primary₀ j m)

  restriction-mono : (q : ℕ) → 2 ≤ q → q ≤ pow2 (suc j) → q ≤ m
    → (a b : S.H (m + predℕ q) X)
    → S.restrict j m (m + predℕ q) a ≡ S.restrict j m (m + predℕ q) b → a ≡ b
  restriction-mono zero qpos = Empty.rec (¬-<-zero qpos)
  restriction-mono (suc r) qpos low st = same-from-exact (suc r) qpos low st
    (FE.kernel→image (m + r) (S.ell j m) Comparison.compare
      (Comparison.at-degree (m + r) bound (≤-trans zero-<suc st)))
    where
    bound : 2 + (m + r) ≤ suc (m + m)
    bound = suc-≤-suc (subst (_≤ m + m) (+-suc m r) (≤-+ˡ {k = m} st))
