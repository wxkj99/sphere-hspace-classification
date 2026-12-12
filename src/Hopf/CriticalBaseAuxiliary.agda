module Hopf.CriticalBaseAuxiliary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_; _∘∙_; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; isSetℕ)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.AdemPresentation using (Sq; _*A_; _+A_)
open import Hopf.Dimensions using (pow2)
open import Hopf.ActionLaws using (zeroH; act-mul)
open import Hopf.CriticalLoopBoundary using (Fib)
open import Hopf.LoopingAction using (tag; tag-cast; untag)
import Hopf.PrimaryFiber as S
import Hopf.CriticalColumn as Columns
import Hopf.CriticalFiberClass as FiberClass
import Hopf.CriticalMatrixFiber as Matrix
import Hopf.CriticalBaseAdem as Adem

data Coordinate : Type where
  one three four : Coordinate

weight : Coordinate → ℕ
weight one = 1
weight three = 3
weight four = 4

module Column = Columns.At Coordinate weight 12
open Column using (Column; primary; Row; coordinate; scale; add; eval; eval-pull)

E : Pointed₀
E = Fib primary

-- E is literally the fiber of (Sq¹,Sq³,Sq⁴) on K₁₂. The auxiliary
-- secondary class is supplied under a truncation together with its
-- prescribed fiber restriction.
psi-row : Row 5
psi-row = add (add (scale (Sq 4) (coordinate one)) (scale (Sq 2) (coordinate three)))
  (scale (Sq 1) (coordinate four))

module Psi = FiberClass.At (EM∙ ℤ/2 12) Column primary 16 (eval psi-row)

auxiliary : PT.∥ Psi.Extension ∥₁
auxiliary = Psi.extend (eval-pull psi-row ∙ cong (S.rho 12 5) Adem.psi-relation)

theta : EM∙ ℤ/2 12 →∙ EM∙ ℤ/2 18
theta = S.s 4 14 ∘∙ S.s 2 12

row₀ : Row 7
row₀ = scale (Sq 4) (coordinate three)
row₁ : Row 8
row₁ = add (scale (Sq 7) (coordinate one)) (scale (Sq 4) (coordinate four))
row₂ : Row 10
row₂ = add (scale (Sq 6 *A Sq 3) (coordinate one))
  (scale (Sq 7 +A (Sq 6 *A Sq 1)) (coordinate three))

module Product = Matrix.FiniteTarget 2 (λ r → 18 + pow2 r)
primary′ : EM∙ ℤ/2 18 →∙ Product.Product
primary′ = S.primary 2 18 , S.primary₀ 2 18

κ : (r : ℕ) → r ≤ 2 → S.H (18 + pow2 r) (typ Column)
κ zero le = eval row₀
κ (suc zero) le = eval row₁
κ (suc (suc zero)) le = eval row₂
κ (suc (suc (suc r))) le = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred le)))

module Diagram = Product.Classes.Given primary primary′ theta κ

private
  align : ∀ m a b → (m + b) + a ≡ m + (a + b)
  align m a b = sym (+-assoc m b a) ∙ cong (m +_) (+-comm b a)
  fixed-class : ∀ {X : Type} {n} (p : n ≡ n) (a : S.H n X) → subst (λ d → S.H d X) p a ≡ a
  fixed-class {X} {n} p a = cong (λ e → subst (λ d → S.H d X) e a) (isSetℕ _ _ p refl)
    ∙ substRefl {B = λ d → S.H d X} {x = n} a

  theta-class : S.rho 12 6 Adem.theta ≡ ST.∣ fst theta ∣₂
  theta-class = act-mul 12 4 2 (Sq 4) (Sq 2) (S.ι 12)
    ∙ fixed-class (align 12 4 2) _

  theta-post : ∀ a → tag (12 + (a + 6)) (S.rho 12 (a + 6) (Sq a *A Adem.theta))
    ≡ tag (18 + a) ST.∣ (λ x → S.s a 18 .fst (fst theta x)) ∣₂
  theta-post a = cong (tag (12 + (a + 6))) (act-mul 12 a 6 (Sq a) Adem.theta (S.ι 12))
    ∙ tag-cast (align 12 a 6) _
    ∙ cong (tag (18 + a)) (cong (S.act 18 a (Sq a)) theta-class)

  rows : (r : ℕ) (le : r ≤ 2) → S.pull (18 + pow2 r) (fst primary) (κ r le)
    ≡ ST.∣ (λ x → S.s (pow2 r) 18 .fst (fst theta x)) ∣₂
  rows zero le = eval-pull row₀ ∙ cong (S.rho 12 7) Adem.matrix-row₀ ∙ untag 19 (theta-post 1)
  rows (suc zero) le = eval-pull row₁ ∙ cong (S.rho 12 8) Adem.matrix-row₁ ∙ untag 20 (theta-post 2)
  rows (suc (suc zero)) le = eval-pull row₂ ∙ cong (S.rho 12 10) Adem.matrix-row₂ ∙ untag 22 (theta-post 4)
  rows (suc (suc (suc r))) le = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred le)))

-- The matrix is realized on representatives and nullhomotopies, giving
-- the actual pointed map E₁₂ → F₂,₁₈ covering Sq⁴ Sq².
maps : PT.∥ Diagram.Diagram ∥₁
maps = Diagram.realize (λ r le → ≤-trans (16 , refl) ≤SumLeft) rows

open Diagram public using (module Chosen)
