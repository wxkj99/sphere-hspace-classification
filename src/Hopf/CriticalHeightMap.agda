module Hopf.CriticalHeightMap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; _∘∙_; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Hopf.CycleModule using (NormalizedFamily)
open import Hopf.AdemPresentation using (Op; _+A_; _*A_; Sq)
open import Hopf.Dimensions using (pow2; pow2-mono; pow2-positive)
open import Hopf.ActionLaws using (plusH; zeroH; zero-cast; pull-plus; act-pull; act-mul; act-add)
import Hopf.PrimaryFiber as S
import Hopf.SecondaryExistence as C
import Hopf.CriticalHeightRows as Rows
import Hopf.CriticalHeightCycle as Canonical
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalMatrixFiber as Matrix
open import Hopf.CriticalLoopBoundary using (Fib; include)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Hopf.LoopingAction using (Gr; tag; tag-cast; untag; down; τ-pull)
import Hopf.LoopClassEvaluation as Loop
import Hopf.BarLinearity as Bar
open import Cubical.Relation.Nullary using (yes; no)

private
  align : ∀ m d n → (m + n) + d ≡ m + (d + n)
  align m d n = sym (+-assoc m n d) ∙ cong (m +_) (+-comm n d)
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) (m : ℕ) where
  module R = Rows.At j large Z
  open R.M using (Target; old; star; sum; scale; nil; ∂; row; h₂)
  h = pow2 j

  Base : Pointed₀
  Base = EM∙ ℤ/2 m
  Base′ : Pointed₀
  Base′ = EM∙ ℤ/2 (m + h₂)
  Column : Pointed₀
  Column = (S.B j m × S.K ((m + h₂) + h)) , S.b₀ j m , 0ₖ ((m + h₂) + h)

  θ : Base →∙ Base′
  θ = S.s h₂ m
  private
    extra : Base →∙ EM∙ ℤ/2 ((m + h₂) + h)
    extra = S.s h (m + h₂) ∘∙ θ

  primary : Base →∙ Column
  primary .fst x = S.primary j m x , fst extra x
  primary .snd i = S.primary₀ j m i , snd extra i

  ExtendedFiber : Pointed₀
  ExtendedFiber = Fib primary

  -- Interpret the complete target module in cohomology of the extended
  -- primary column. The star coordinate is the extra composite square.
  eval : ∀ {n} → Target n → S.H (m + n) (typ Column)
  eval {n} (old v) = S.pull (m + n) fst (C.βClass j n m v)
  eval star = subst (λ k → S.H k (typ Column)) (align m h h₂) ST.∣ snd ∣₂
  eval {n} (sum v w) = plusH (m + n) (eval v) (eval w)
  eval (scale {d} {n} a v) = subst (λ k → S.H k (typ Column)) (align m d n)
    (S.act (m + n) d a (eval v))
  eval {n} nil = zeroH (m + n)

  eval-pull : ∀ {n} (v : Target n) → S.pull (m + n) (fst primary) (eval v) ≡ S.rho m n (∂ v)
  eval-pull {n} (old v) = pull-comp (m + n) (fst primary) fst (C.βClass j n m v)
    ∙ C.Coefficients.total-pull j m n v
  eval-pull star = sym (substCommSlice (λ k → S.H k (typ Column)) (λ k → S.H k (S.K m))
      (λ k → S.pull k (fst primary)) (align m h h₂) ST.∣ snd ∣₂)
    ∙ sym (act-mul m h h₂ (Sq h) (Sq h₂) (S.ι m))
  eval-pull {n} (sum v w) = sym (pull-plus (m + n) (fst primary) (eval v) (eval w))
    ∙ cong₂ (plusH (m + n)) (eval-pull v) (eval-pull w)
    ∙ sym (act-add m n (∂ v) (∂ w) (S.ι m))
  eval-pull (scale {d} {n} a v) = sym (substCommSlice (λ k → S.H k (typ Column)) (λ k → S.H k (S.K m))
      (λ k → S.pull k (fst primary)) (align m d n) (S.act (m + n) d a (eval v)))
    ∙ cong (subst (λ k → S.H k (S.K m)) (align m d n))
      (sym (act-pull (m + n) d a (fst primary) (eval v)) ∙ cong (S.act (m + n) d a) (eval-pull v))
    ∙ sym (act-mul m d n a (∂ v) (S.ι m))
  eval-pull nil = refl

  module Product = Matrix.FiniteTarget (suc j) (λ r → (m + h₂) + pow2 r)
  primary′ : Base′ →∙ Product.Product
  primary′ = S.primary (suc j) (m + h₂) , S.primary₀ (suc j) (m + h₂)

  κ : (r : ℕ) → r ≤ suc j → S.H ((m + h₂) + pow2 r) (typ Column)
  κ r le = subst (λ k → S.H k (typ Column)) (sym (align m (pow2 r) h₂)) (eval (row r le))

  module Diagram = Product.Classes.Given primary primary′ θ κ

  private
    rows : ∀ r le → S.pull ((m + h₂) + pow2 r) (fst primary) (κ r le)
      ≡ ST.∣ (λ x → S.s (pow2 r) (m + h₂) .fst (fst θ x)) ∣₂
    rows r le = sym (substCommSlice (λ k → S.H k (typ Column)) (λ k → S.H k (S.K m))
        (λ k → S.pull k (fst primary)) (sym e) (eval (row r le)))
      ∙ cong (subst (λ k → S.H k (S.K m)) (sym e))
        (eval-pull (row r le) ∙ cong (S.rho m (pow2 r + h₂)) (R.boundary-row r le)
         ∙ act-mul m (pow2 r) h₂ (Sq (pow2 r)) (Sq h₂) (S.ι m))
      ∙ subst⁻Subst (λ k → S.H k (S.K m)) e ST.∣ (λ x → S.s (pow2 r) (m + h₂) .fst (fst θ x)) ∣₂
      where e = align m (pow2 r) h₂

    positive : ∀ r → r ≤ suc j → 2 ≤ (m + h₂) + pow2 r
    positive r le = ≤-trans (pow2-mono {1} {suc j} (suc-≤-suc zero-≤))
      (≤-trans (≤SumRight {n = h₂} {k = m}) ≤SumLeft)

  -- A genuine pointed map E_m → F_(j+1,m+2h), with the prescribed loop
  -- matrix restriction. There is no remaining Row₀ or homotopy input.
  maps : PT.∥ Diagram.Diagram ∥₁
  maps = Diagram.realize positive rows

  open Diagram public using (module Chosen)

  module Substitution (D : Diagram.Diagram) where
    β = Diagram.matrix D
    private
      module Ch = Diagram.Chosen D
      m′ = m + h₂
      pre : Gr (typ Product.Product) → Gr (typ Column)
      pre (n , x) = tag n (S.pull n (fst β) x)
      eTag : ∀ {n} → Target n → Gr (typ Column)
      eTag {n} v = tag (m + n) (eval v)
      run : ∀ {d} → Op d → Gr (typ Column) → Gr (typ Column)
      run {d} a (n , x) = tag (n + d) (S.act n d a x)
      eCast : ∀ {n n′} (p : n ≡ n′) (v : Target n) → eTag (subst Target p v) ≡ eTag v
      eCast p v i = tag (m + p (~ i)) (eval (subst-filler Target p v (~ i)))
      eScale : ∀ {d n} (a : Op d) (v : Target n) → eTag (scale a v) ≡ run a (eTag v)
      eScale {d} {n} a v = tag-cast (align m d n) (S.act (m + n) d a (eval v))

    module Degree (q : ℕ) (v : Hopf.CycleModule.L (suc j) q) where
      private
        module Co = C.Coefficients (suc j) m′
        total-path = align m q h₂
        N = m + (q + h₂)
        R : S.H (m′ + q) (typ Product.Product) → Target (q + h₂) → Type
        R x w = subst (λ k → S.H k (typ Column)) total-path (S.pull (m′ + q) (fst β) x) ≡ eval w

        coord : ∀ r (le : r ≤ suc j) d (p : d + pow2 r ≡ q) (a : Op d)
          → pre (tag (m′ + q) (Co.coord r le d p a)) ≡ run a (eTag (row r le))
        coord r le d p a = cong pre (outer ∙ tag-cast (align m′ d w) inner)
          ∙ cong (tag ((m′ + w) + d)) (sym (act-pull (m′ + w) d a (fst β) proj))
          ∙ cong (run a) (cong (tag (m′ + w)) (Diagram.represents D r le)
            ∙ tag-cast (sym (align m w h₂)) (eval (row r le)))
          where
          w = pow2 r
          proj : S.H (m′ + w) (typ Product.Product)
          proj = ST.∣ (λ y → y r le) ∣₂
          inner = S.act (m′ + w) d a proj
          shifted = subst (λ k → S.H k (typ Product.Product)) (align m′ d w) inner
          outer : tag (m′ + q) (Co.coord r le d p a) ≡ tag (m′ + (d + w)) shifted
          outer i = tag (m′ + p (~ i)) (subst-filler (λ k → S.H (m′ + k) (typ Product.Product)) p shifted (~ i))

        cell : ∀ r le → R (Co.term q v r le (≤Dec (pow2 r) q)) (R.M.cell v r le)
        cell r le with ≤Dec (pow2 r) q
        ... | no _ = zero-cast total-path
        ... | yes (d , p) = untag N (tag-cast total-path (S.pull (m′ + q) (fst β) (Co.coord r le d p a))
            ∙ coord r le d p a ∙ sym (eCast grade (scale a (row r le)) ∙ eScale a (row r le)))
          where
          a = v r le d p
          grade = +-assoc d (pow2 r) h₂ ∙ cong (_+ h₂) p

        step : ∀ x y w z → R x w → R y z → R (plusH (m′ + q) x y) (sum w z)
        step x y w z px py = cong (subst (λ k → S.H k (typ Column)) total-path)
            (sym (pull-plus (m′ + q) (fst β) x y))
          ∙ fromPathP (λ i → plusH (total-path i)
            (subst-filler (λ k → S.H k (typ Column)) total-path (S.pull (m′ + q) (fst β) x) i)
            (subst-filler (λ k → S.H k (typ Column)) total-path (S.pull (m′ + q) (fst β) y) i))
          ∙ cong₂ (plusH N) px py

        fold-related : ∀ k (x : (r : ℕ) → r ≤ k → S.H (m′ + q) (typ Product.Product))
          (w : (r : ℕ) → r ≤ k → Target (q + h₂))
          → (∀ r le → R (x r le) (w r le))
          → R (Hopf.AdemPresentation.fold≤ k (plusH (m′ + q)) x) (Hopf.AdemPresentation.fold≤ k sum w)
        fold-related zero x w same = same 0 ≤-refl
        fold-related (suc k) x w same = step
          (Hopf.AdemPresentation.fold≤ k (plusH (m′ + q)) (λ r le → x r (≤-suc le)))
          (x (suc k) ≤-refl)
          (Hopf.AdemPresentation.fold≤ k sum (λ r le → w r (≤-suc le)))
          (w (suc k) ≤-refl)
          (fold-related k (λ r le → x r (≤-suc le)) (λ r le → w r (≤-suc le)) (λ r le → same r (≤-suc le)))
          (same (suc k) ≤-refl)

      coefficients : subst (λ k → S.H k (typ Column)) total-path
        (S.pull (m′ + q) (fst β) (C.βClass (suc j) q m′ v)) ≡ eval (R.M.U v)
      coefficients = fold-related (suc j) (λ r le → Co.term q v r le (≤Dec (pow2 r) q)) (R.M.cell v) cell

      graded-coefficients : pre (tag (m′ + q) (C.βClass (suc j) q m′ v)) ≡ eTag (R.M.U v)
      graded-coefficients = sym (tag-cast total-path (S.pull (m′ + q) (fst β) (C.βClass (suc j) q m′ v)))
        ∙ cong (tag N) coefficients

    -- Restriction of any secondary representative is the transgression
    -- of the substituted coefficient row on the extended column.
    restriction : ∀ k (v : Hopf.CycleModule.L (suc j) (suc k))
      (η : S.H (m′ + k) (S.F (suc j) m′))
      → S.restrict (suc j) m′ (m′ + k) η ≡ Bar.barL (suc j) (suc k) m′ v
      → tag (m′ + k) (S.pull (m′ + k) (include primary) (S.pull (m′ + k) (fst Ch.T) η))
        ≡ down Column (eTag (R.M.U v))
    restriction k v η res = cong (tag t)
        (pull-comp t (include primary) (fst Ch.T) η
        ∙ cong (λ f → S.pull t f η) (funExt Ch.restrict)
        ∙ sym (pull-comp t (fst (Ω→ β)) (S.ell (suc j) m′) η)
        ∙ cong (S.pull t (fst (Ω→ β))) (res ∙ sym (Loop.Calculation.trans-total (suc j) m′ k v))
        ∙ sym (τ-pull β t top))
      ∙ cong (down Column) (cong pre (tag-cast (+-suc m′ k) (C.βClass (suc j) (suc k) m′ v))
        ∙ Degree.graded-coefficients (suc k) v)
      where
      t = m′ + k
      top = subst (λ n → S.H n (typ Product.Product)) (+-suc m′ k) (C.βClass (suc j) (suc k) m′ v)

  module Standard where
    module Cycle = Canonical.At j large Z
    private
      qlo : 2 ≤ suc h₂
      qlo = suc-≤-suc (pow2-positive (suc j))
      qhi : suc h₂ ≤ pow2 (suc (suc j))
      qhi = ≤-+-≤ (pow2-positive (suc j)) ≤-refl
      stable : 1 ≤ m → suc h₂ ≤ m + h₂
      stable positive = ≤-+-≤ positive ≤-refl

    class : 1 ≤ m → S.H ((m + h₂) + h₂) (S.F (suc j) (m + h₂))
    class positive = Core.L (suc j) (suc h₂) (m + h₂) Cycle.standard qlo qhi (stable positive) .fst .fst

    restriction : (D : Diagram.Diagram) (positive : 1 ≤ m)
      → tag ((m + h₂) + h₂)
          (S.pull ((m + h₂) + h₂) (include primary)
            (S.pull ((m + h₂) + h₂) (fst (Diagram.Chosen.T D)) (class positive)))
        ≡ down Column (tag (m + (suc h₂ + h₂)) (eval (R.M.U Cycle.vector)))
    restriction D positive = Substitution.restriction D h₂ Cycle.vector (class positive)
      (Core.L (suc j) (suc h₂) (m + h₂) Cycle.standard qlo qhi (stable positive) .fst .snd)
