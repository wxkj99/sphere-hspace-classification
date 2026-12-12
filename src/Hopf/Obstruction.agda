module Hopf.Obstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Nat using (ℕ; suc; _+_; predℕ; +-suc)
open import Cubical.Data.Bool using (dichotomyBool)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int using (isEven)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Susp.Base using (Susp)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as EMH
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariantPush; Hopfα; Hopfβ)
import Cubical.ZCohomology.Base as ZH
open import Hopf.Dimensions
open import Hopf.Invariant
open import Hopf.Conclusion
import Hopf.Algebra as Alg
import Hopf.Secondary as S
import Hopf.Decomposition as Decomp
import Hopf.ActionLaws as Law
open import Hopf.FiniteLifts using (primary-lift)
open import Hopf.IntegerModel public using (integer-model)
open import Hopf.ConeGap using (cone-gap)
import Hopf.TopReduction as Top
import Hopf.CupReduction as Cup
open import Hopf.CupComparison using (cone-cup-comparison)
open import Hopf.SuspensionGap using (suspend-zero-group)
open import Hopf.SquareStability using (reflect-top)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Cubical.HITs.Pushout.Base using () renaming (inl to conePt)
open import Cubical.Data.Unit using (tt)
open import Hopf.FiniteSum using (foldJ-closed)
open import Hopf.DyadicProducts using (decomposable-Sq)
open import Cubical.Foundations.Transport using (substCommSlice)

zeroH : ∀ {X} n → S.H n X
zeroH n = EMH.0ₕ n {G = ℤ/2}

square : ∀ {X} m r → S.H m X → S.H (m + r) X
square m r = S.act m r (Alg.Sq r)

Gap : ℕ → ℕ → Type → Type
Gap m d X = (v : ℕ) → 0 < v → v < d → (a : S.H (m + v) X) → a ≡ zeroH (m + v)

-- The primary branch is simply the Adem relation on a class with a gap.
adem-gap : ∀ d → 2 ≤ d → ¬ Power d → (X : Type) → Gap d d X → (x : S.H d X)
         → square d d x ≡ zeroH (d + d)
adem-gap d d≥2 nonpower X gap x = PT.rec (ST.squash₂ _ _) use decomposable
  where
  -- Expand Sq^r Sq^(2^a) for d = 2^a + r, 0 < r < 2^a.
  -- The u=0 binomial coefficient is odd, so Sq^d is a sum of products.
  decomposable : PT.∥ Σ[ ts ∈ Alg.Products d ] (Alg.Sq d ≡ Alg.value ts) ∥₁
  decomposable = decomposable-Sq d d≥2 nonpower

  kills-products : (ts : Alg.Products d) → S.act d d (Alg.value ts) x ≡ zeroH (d + d)
  kills-products = Law.kills-products d x gap

  use : Σ[ ts ∈ Alg.Products d ] (Alg.Sq d ≡ Alg.value ts) → square d d x ≡ zeroH (d + d)
  use (ts , path) = cong (λ a → S.act d d a x) path ∙ kills-products ts

SuspendedRule : ℕ → Type₁
SuspendedRule d = (Y : Type) → Gap (suc d) d Y → (v : S.H (suc d) Y)
                → square (suc d) d v ≡ zeroH (suc d + d)

module Apply (k : ℕ) (high : 3 ≤ k) where
  private module D = Decomp.At k high
  open D using (M; d; target)

  rule : SuspendedRule d
  rule Y gap v = PT.rec (ST.squash₂ _ _) use lifts
    where
    LiftOfV = Σ[ g ∈ (Y → S.F k M) ] (S.pull M g (S.u k M) ≡ v)

    -- A simultaneous nullhomotopy of finitely many primary squares.
    lifts : PT.∥ LiftOfV ∥₁
    lifts = primary-lift k M Y gap v

    use : LiftOfV → square M d v ≡ zeroH target
    use (g , covers) = natural ∙ cong (S.pull target g) D.D ∙ rhs-zero terms-zero
      where
      natural : square M d v ≡ S.pull target g D.baseSquare
      natural = cong (square M d) (sym covers) ∙ Law.act-pull M d (Alg.Sq d) g (S.u k M)
              ∙ cong (S.pull target g) (Law.act-pull M d (Alg.Sq d) (S.p k M) (S.ι M))

      range : (t : Alg.J k) → (0 < predℕ (Alg.weight t)) × (predℕ (Alg.weight t) < d)
      range t = predℕ-≤-predℕ low , subst (_≤ d) (sym prev) upper
        where
        low : 2 ≤ Alg.weight t
        low = ≤-+-≤ (pow2-positive (Alg.iOf t)) (pow2-positive (Alg.jOf t))
        prev = positive-pred _ (≤-trans ≤-sucℕ low)
        upper : Alg.weight t ≤ d
        upper = ≤-+-≤ (pow2-mono (≤-trans (Alg.i≤j t) (Alg.j≤k t))) (pow2-mono (Alg.j≤k t))

      terms-zero : (t : Alg.J k) → S.pull (M + predℕ (Alg.weight t)) g (D.intermediate t) ≡ zeroH (M + predℕ (Alg.weight t))
      terms-zero t = gap (predℕ (Alg.weight t)) (range t .fst) (range t .snd)
                     (S.pull (M + predℕ (Alg.weight t)) g (D.intermediate t))

      -- Pullback distributes over the finite sum and all the coefficient
      -- operations commute with pullback and send zero to zero.
      rhs-zero : ((t : Alg.J k) → S.pull (M + predℕ (Alg.weight t)) g (D.intermediate t) ≡ zeroH (M + predℕ (Alg.weight t)))
               → S.pull target g D.rhs ≡ zeroH target
      rhs-zero all-zero = foldJ-closed P D.zeroH (Law.plusH target) refl combine k D.rhsTerm term
        where
        P : S.H target D.X → Type
        P a = S.pull target g a ≡ zeroH target
        combine : ∀ a b → P a → P b → P (Law.plusH target a b)
        combine a b pa pb = sym (Law.pull-plus target g a b)
          ∙ cong₂ (Law.plusH target) pa pb ∙ Law.zero-plus target
        term : (t : Alg.J k) → P (D.rhsTerm t)
        term t = sym (substCommSlice (λ n → S.H n D.X) (λ n → S.H n Y)
                        (λ n → S.pull n g) path (S.act n b op a))
          ∙ cong (subst (λ n → S.H n Y) path)
              (sym (Law.act-pull n b op g a) ∙ cong (S.act n b op) (all-zero t)
               ∙ Law.act-zero {Y} n b op)
          ∙ Law.zero-cast {Y} path
          where
          n = M + predℕ (Alg.weight t)
          b = Alg.bDegree k t
          op = Alg.coefficients k high t
          a = D.intermediate t
          path = D.term-degree t

-- The coefficient change starts at Cubical's actual integral class.
reduce₂ : ∀ {X : Type} n → ZH.coHom n X → S.H n X
reduce₂ = Cup.reduce

module Cone (k : ℕ) (f : AttachingMap k) where
  d = 2 + k
  Cf = HopfInvariantPush k (fst f)
  x : S.H d Cf
  x = reduce₂ d (Hopfα k f)

  gap : Gap d d Cf
  gap = cone-gap k f

  -- Mod-two reduction of α² = H(f)β, β maps to the nonzero top
  -- generator, and Sq^d x = x².  This is the parity bridge, not D.
  index : d + d ≡ 4 + (k + k)
  index = cong (λ n → suc (suc n)) (+-suc k (suc k) ∙ cong suc (+-suc k k))

  z : S.H (d + d) Cf
  z = subst (λ n → S.H n Cf) (sym index) (reduce₂ _ (Hopfβ k f))

  top-nonzero : ¬ (z ≡ zeroH (d + d))
  top-nonzero = Top.ConeTop.top-nonzero k f (d + d) (sym index)

  private module R = Cup.Cone k f

  -- The remaining geometric bridge: compare the two constructions of cup
  -- square under the concrete coefficient map (both live in degree d+d).
  cup-comparison : R.CupCompatibility
  cup-comparison = cone-cup-comparison k f

  odd-square : Odd (H k f) → square d d x ≡ z
  odd-square = R.odd-square-from-cup cup-comparison

  parity : square d d x ≡ zeroH (d + d) → Even (H k f)
  parity vanishes = select (dichotomyBool (isEven (H k f)))
    where
    select : Even (H k f) ⊎ Odd (H k f) → Even (H k f)
    select (inl even) = even
    select (inr odd) = Empty.rec (top-nonzero (sym (odd-square odd) ∙ vanishes))

  Y = Susp Cf
  v : S.H (suc d) Y
  v = suspend-class d x

  suspended-gap : Gap (suc d) d Y
  suspended-gap e lo hi = suspend-zero-group (Cf , conePt tt) (suc (k + e)) (gap e lo hi)

  -- Stability of Sq followed by injectivity of the single suspension.
  reflect : square (suc d) d v ≡ zeroH (suc d + d) → square d d x ≡ zeroH (d + d)
  reflect = reflect-top (suc k) (Cf , conePt tt) x

primary-even : Primary
primary-even k notPower f = C.parity (adem-gap C.d ≤SumLeft notPower C.Cf C.gap C.x)
  where module C = Cone k f

secondary-even : Secondary
secondary-even k (t , dim) f = C.parity (C.reflect (at-d C.Y C.suspended-gap C.v))
  where
  module C = Cone k f
  at-d : SuspendedRule C.d
  at-d = subst SuspendedRule (sym dim) (Apply.rule (3 + t) (t , Cubical.Data.Nat.+-comm t 3))
