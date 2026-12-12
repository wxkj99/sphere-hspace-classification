{-# OPTIONS --safe #-}
module Hopf.RelationDual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; true≢false)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinSet→Discrete)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.BarSplitting using (opSpace; C₁-fin)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.ExpansionCoordinates
open import Hopf.RelationDefinitions using (total)
open import Hopf.RelationRows using (Ideal; Colon)
open import Hopf.RelationPeak using (Clear)
open import Hopf.SyzygySearch using (search)
open import Hopf.FiniteSeparation using (module Separate)

-- The dual form of the remaining calculation is an assertion about
-- Bool-valued functions on the finite operation tables.
record Dual (n : ℕ) : Type where
  field
    eval : Op n → Bool
    additivity : ∀ x y → eval (x +A y) ≡ eval x ⊕ eval y
  nil : eval zeroOp ≡ false
  nil = cong eval (sym (Space.unit (opSpace n) zeroOp)) ∙ additivity zeroOp zeroOp ∙ cancel (eval zeroOp)
    where
    cancel : ∀ b → b ⊕ b ≡ false
    cancel false = refl
    cancel true = refl
open Dual

Kills : ∀ {n} → Dual n → ℕ → Type
Kills {n} f i = ∀ d (p : d + pow2 i ≡ n) (a : Op d) → eval f (subst Op p (a *A Sq (pow2 i))) ≡ false

-- f ∈ B_{j−1} ∩ ker D_j, in the shorthand of the manuscript.  At
-- j = 0 and j = 1 the set of strictly lower constraints is empty.
Closed : ∀ {n} → ℕ → Dual n → Type
Closed j f = ∀ i → i ≤ j → ¬ (j ≡ suc i) → Kills f i

-- g ∈ B_j with D_j g = f.  A mere witness suffices throughout.
Primitive : ∀ k j d → d + pow2 j ≡ total k → Dual d → Type
Primitive k j d p f = PT.∥ Σ[ g ∈ Dual (total k) ]
  (((i : ℕ) → i < j → Kills g i) × ((a : Op d) → eval g (subst Op p (a *A Sq (pow2 j))) ≡ eval f a)) ∥₁

Slice : ℕ → ℕ → Type
Slice k j = ∀ d (p : d + pow2 j ≡ total k) (f : Dual d)
          → Closed j f → Primitive k j d p f

Exact : ℕ → Type
Exact k = ∀ j → j < k → Slice k j

private
  -- Killing each admissible coordinate suffices to kill the entire
  -- right ideal. No choice of a basis of Op enters this argument.
  vanish : ∀ {n} (g : Dual n) j → (∀ i → i < j → Kills g i)
    → (x : Op n) → Ideal j x → eval g x ≡ false
  vanish g zero h x e = cong (eval g) e ∙ nil g
  vanish {n} g (suc j) h x (v , e) = cong (eval g) (sym e) ∙ sum j (boundaryCell v) cell
    where
    cell : ∀ i p → eval g (boundaryCell v i p) ≡ false
    cell i p with ≤Dec (pow2 i) n
    ... | no _ = nil g
    ... | yes (d , r) = h i (suc-≤-suc p) d r (v i p d r)
    sum : ∀ k (f : (i : ℕ) → i ≤ k → Op n) → (∀ i p → eval g (f i p) ≡ false)
      → eval g (fold≤ k _+A_ f) ≡ false
    sum zero f z = z 0 ≤-refl
    sum (suc k) f z = additivity g (fold≤ k _+A_ (λ i p → f i (≤-suc p))) (f _ ≤-refl)
      ∙ cong₂ _⊕_ (sum k _ (λ i p → z i (≤-suc p))) (z _ ≤-refl)

  Image : ∀ j {n} → Op n → Type
  Image j {n} x = Σ[ v ∈ L j n ] (Clear v × (boundary v ≡ x))

  clearOne : ∀ j i → i ≤ j → ¬ (j ≡ suc i) → ∀ {d n} (r : d + pow2 i ≡ n) (w : Op d)
           → Image j (subst Op r (w *A Sq (pow2 i)))
  clearOne j i p gap {d} {n} r w = singleton i d w , clear , boundary-singleton i d w p r
    where
    clear : Clear (singleton {j} {n} i d w)
    clear l h q s e = singleton-miss i d w l h q s (λ path → gap (e ∙ cong suc (sym path)))

  clearSum : ∀ {j n} (x y : Op n) → Image j x → Image j y → Image j (x +A y)
  clearSum x y (v , a , p) (w , b , q) = plusCoords v w ,
    (λ i h d s e → cong₂ _+A_ (a i h d s e) (b i h d s e) ∙ Space.unit (opSpace d) zeroOp) ,
    boundary-plus v w ∙ cong₂ _+A_ p q

  clean : ∀ {j n} → L j n → L j n
  clean {j} v i h d s with discreteℕ j (suc i)
  ... | yes _ = zeroOp
  ... | no _ = v i h d s

  clean-fixes : ∀ {j n} (v : L j n) → Clear v → clean v ≡ v
  clean-fixes {j} v ok t i h d s = at i h d s t
    where
    at : ∀ i h d s → clean v i h d s ≡ v i h d s
    at i h d s with discreteℕ j (suc i)
    ... | yes e = sym (ok i h d s e)
    ... | no _ = refl

  clean-clear : ∀ {j n} (v : L j n) → Clear (clean v)
  clean-clear {j} v i h d s e with discreteℕ j (suc i)
  ... | yes _ = refl
  ... | no miss = E.rec (miss e)

-- All search is computational, using the actual enumeration of Op.
module Finite (ord : ∀ n → isFinOrd (Op n)) where
  private
    decide : ∀ j {n} (x : Op n) → Dec (Image j x)
    decide j {n} x with search (C₁-fin ord j n) (λ v → boundary (clean v) ≡ x)
                          (λ v → isFinSet→Discrete (isFinOrd→isFinSet (ord n)) (boundary (clean v)) x)
    ... | yes (v , p) = yes (clean v , clean-clear v , p)
    ... | no absent = no λ { (v , c , p) → absent (v , cong boundary (clean-fixes v c) ∙ p) }

    absent : ∀ {k} j → Slice k j → ∀ d (p : d + pow2 j ≡ total k)
      (x : Op d) → Ideal j (subst Op p (x *A Sq (pow2 j))) → ¬ Image j x → E.⊥
    absent {k} j exact d p x ideal miss = PT.rec E.isProp⊥ contradict (exact d p f closed)
      where
      open Separate (opSpace d) x
      S : Subspace
      S = record
        { P = Image j
        ; dec = decide j
        ; base = zeroCoords , (λ _ _ _ _ _ → refl) , boundary-zero j d
        ; plus = clearSum
        ; avoid = miss
        }
      module B = Witness (separate (ord d) S)
      f : Dual d
      f = record { eval = B.bit ; additivity = B.linear }
      closed : Closed j f
      closed i u gap n r w = B.kernel _ (clearOne j i u gap r w)
      contradict : (Σ[ g ∈ Dual (total k) ]
        (((i : ℕ) → i < j → Kills g i) × ((a : Op d) → eval g (subst Op p (a *A Sq (pow2 j))) ≡ eval f a))) → E.⊥
      contradict (g , kills , factor) = true≢false
        (sym B.nonzero ∙ sym (factor x) ∙ vanish g j kills (subst Op p (x *A Sq (pow2 j))) ideal)

  -- Finite search extracts an explicit clear decomposition from its mere
  -- existence. This is used independently of dual exactness at the top row.
  choose-image : ∀ j {n} (x : Op n)
    → PT.∥ Σ[ v ∈ L j n ] (Clear v × (boundary v ≡ x)) ∥₁
    → Σ[ v ∈ L j n ] (Clear v × (boundary v ≡ x))
  choose-image j x mere = choose (decide j x)
    where
    choose : Dec (Image j x) → Image j x
    choose (yes result) = result
    choose (no absent) = E.rec (PT.rec E.isProp⊥ absent mere)

  slice-right-exact : ∀ k j → Slice k j → ∀ d (p : d + pow2 j ≡ total k) (x : Op d)
    → Ideal j (subst Op p (x *A Sq (pow2 j)))
    → Σ[ v ∈ L j d ] (Clear v × (boundary v ≡ x))
  slice-right-exact k j exact d p x ideal with decide j x
  ... | yes witness = witness
  ... | no miss = E.rec (absent {k} j exact d p x ideal miss)

  right-exact : ∀ k → Exact k → Colon k
  right-exact k exact j h = slice-right-exact k j (exact j h)
