{-# OPTIONS --safe #-}
module Hopf.RelationTopRow where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-comm; inj-+m; predℕ)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (true; false; false≢true)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2; pow2-mono)
open import Hopf.CycleModule using (L; boundary)
open import Hopf.RelationPeak using (Clear)
open import Hopf.RelationRows using (RowExact)
open import Hopf.ExpansionCoordinates
open import Hopf.ExplicitRightIdeal using (Expansion; none; term; realize; prefix; realize-prefix; expandSq)
open import Hopf.NormalizedCycles using (Witness)
open import Hopf.NormalizationParity using (power-clearance)
open import Hopf.BarSplitting using (opSpace)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.AdmissibleNormalization using (coverage)
open import Hopf.StableRecognitionIndices using (Weight; rawWord; Admissible; Adm; evalAdm; sumAdm)
open import Hopf.SquareOneDerivative using (tag; cast; untag)
import Hopf.RelationDual as Dual
open import Hopf.FinitePresentation using (finiteOp)

-- The top-row degree is small enough that admissible words give a clear
-- decomposition of every coefficient, not only those satisfying the colon
-- hypothesis. A word with two letters has a strictly lower last square.
Image : (j : ℕ) → ∀ {n} → Op n → Type
Image j {n} x = Σ[ v ∈ L j n ] (Clear v × (boundary v ≡ x))

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]

  zero-image : ∀ j n → Image j (zeroOp {n})
  zero-image j n = zeroCoords , (λ _ _ _ _ _ → refl) , boundary-zero j n

  one-image : ∀ j i → i ≤ j → ¬ (j ≡ suc i)
    → ∀ {d n} (p : d + pow2 i ≡ n) (x : Op d)
    → Image j (subst Op p (x *A Sq (pow2 i)))
  one-image j i le apart p x = singleton i _ x , clear , boundary-singleton i _ x le p
    where
    clear : Clear (singleton {j} i _ x)
    clear l h d q adjacent = singleton-miss i _ x l h d q
      (λ same → apart (adjacent ∙ cong suc (sym same)))

  plus-image : ∀ {j n} (x y : Op n) → Image j x → Image j y → Image j (x +A y)
  plus-image x y (v , a , p) (w , b , q) = plusCoords v w ,
    (λ i h d s e → cong₂ _+A_ (a i h d s e) (b i h d s e)
      ∙ Space.unit (opSpace d) zeroOp) ,
    boundary-plus v w ∙ cong₂ _+A_ p q

  cast-image : ∀ {j n m} (p : n ≡ m) (x : Op n) → Image j x → Image j (subst Op p x)
  cast-image {j} {n} = Cubical.Foundations.Prelude.J
    (λ m p → (x : Op n) → Image j x → Image j (subst Op p x))
    (λ x → subst (Image j) (sym (substRefl {B = Op} x)))

  uncast-image : ∀ {j n m} (p : n ≡ m) (x : Op n) → Image j (subst Op p x) → Image j x
  uncast-image {j} {n} = Cubical.Foundations.Prelude.J
    (λ m p → (x : Op n) → Image j (subst Op p x) → Image j x)
    (λ x → subst (Image j) (substRefl {B = Op} x))

  uncast-witness : ∀ j {n m} (p : n ≡ m) (x : Op n) → Witness j (subst Op p x) → Witness j x
  uncast-witness j {n} = Cubical.Foundations.Prelude.J
    (λ m p → (x : Op n) → Witness j (subst Op p x) → Witness j x)
    (λ x → subst (Witness j) (substRefl {B = Op} x))

  times-witness : ∀ j {m n} (a : Op m) {x : Op n} → Witness j x → Witness j (a *A x)
  times-witness j a (e , path) = prefix a e , cong (a *A_) path ∙ sym (realize-prefix a e)

  single-word : ∀ b → subst Op (+-zero b) (rep (rawWord (b ∷ []))) ≡ Sq b
  single-word b = substCommSlice Raw Op (λ _ → rep) (+-zero b) (rawWord (b ∷ []))
    ∙ Q.eq/ _ _ (unitR (sq b))

  -- The (1,2^k) Adem relation has precisely its odd head coefficient.
  one-power : ∀ k h → 1 ≤ k → pow2 k ≡ h → Sq 1 *A Sq h ≡ Sq (suc h)
  one-power k zero high equality = E.rec
    (¬-<-zero (subst (2 ≤_) equality (pow2-mono {1} high)))
  one-power k (suc h) high equality = Q.eq/ _ _
    (adem 1 (suc h) zero-<suc (suc-≤-suc (≤-trans zero-<suc ≤SumRight)))
    ∙ cong (_+A zeroOp) (head (≤-suc ≤-refl) odd) ∙ Space.runit (opSpace _) _
    where
    odd : choose₂ h 1 ≡ true
    odd = subst (λ n → choose₂ (predℕ n) 1 ≡ true) equality
      (power-clearance k 1 (pow2-mono {1} high))
    head : ∀ p → choose₂ h 1 ≡ true → rep (ademTerm 1 (suc h) 0 p) ≡ Sq (2 + h)
    head p path with choose₂ h 1
    ... | false = E.rec (false≢true path)
    ... | true = Q.eq/ _ _ (unitR (sq (2 + h)))

  -- Three copies of a terminal letter fit below the degree of a word
  -- with at least two admissible letters. Here 2h+1 is below 3h.
  pair-small : ∀ h a b → 2 ≤ h → b + b ≤ a → a + (b + 0) ≤ suc (h + h) → b < h
  pair-small h a b high admissible bounded = choose (splitℕ-< b h)
    where
    choose : (b < h) Cubical.Data.Sum.⊎ (h ≤ b) → b < h
    choose (inl small) = small
    choose (inr large) = E.rec (<-asym strict together)
      where
      strict : suc (h + h) < (h + h) + h
      strict = subst (_< (h + h) + h) (+-comm (h + h) 1) (<-+ˡ {k = h + h} high)
      together : (h + h) + h ≤ suc (h + h)
      together = ≤-trans (≤-+-≤ (≤-trans (≤-+-≤ large large) admissible) large)
        (subst (_≤ suc (h + h)) (cong (a +_) (+-zero b)) bounded)

module At (j : ℕ) (positive : 1 ≤ j) where
  private
    h = pow2 j
    k = suc j
    n = suc (h + h)

    -- Every term in Expansion j has index strictly below j, hence its
    -- promoted coefficient at row j is exactly zero.
    lower-image : ∀ {d} (e : Expansion j d) → Image k (realize e)
    lower-image {d} none = zero-image k d
    lower-image (term i small p x e) = plus-image _ _
      (one-image k i (≤-suc (<-weaken small))
        (λ equal → <-irrefl (subst (i <_) (Cubical.Data.Nat.injSuc equal) small)) p x)
      (lower-image e)

    pair-word : ∀ a b w → Admissible (a ∷ b ∷ w)
      → Weight (a ∷ b ∷ w) ≤ n → Witness j (rep (rawWord (a ∷ b ∷ w)))
    pair-word a b [] (admissible , bpos) bounded = times-witness j (Sq a)
      (uncast-witness j (+-zero b) (rep (rawWord (b ∷ [])))
        (subst (Witness j) (sym (single-word b))
          (expandSq j b bpos (pair-small h a b (pow2-mono {1} positive) admissible bounded))))
    pair-word a b (c ∷ w) (_ , admissible) bounded = times-witness j (Sq a)
      (pair-word b c w admissible (≤-trans (≤SumRight {n = Weight (b ∷ c ∷ w)} {k = a}) bounded))

    top-square : Image k (Sq n)
    top-square = subst (Image k) (one-power k (pow2 k) (≤-suc positive) refl)
      (subst (Image k) (substRefl {B = Op} (Sq 1 *A Sq (pow2 k)))
        (one-image k k ≤-refl
          (λ same → <-irrefl (subst (k <_) (sym same) ≤-refl)) refl (Sq 1)))

    at-admissible : (w : Adm n) → Image k (evalAdm w)
    at-admissible ([] , _ , equality) = E.rec (Cubical.Data.Nat.znots equality)
    at-admissible (a ∷ [] , valid , equality) = subst (Image k) (sym same) top-square
      where
      same : evalAdm (a ∷ [] , valid , equality) ≡ Sq n
      same = untag (cong tag (sym (substCommSlice Raw Op (λ _ → rep) equality (rawWord (a ∷ []))))
        ∙ cast equality (rep (rawWord (a ∷ [])))
        ∙ sym (cast (+-zero a) (rep (rawWord (a ∷ []))))
        ∙ cong tag (single-word a) ∙ cong (λ d → tag (Sq d)) (sym (+-zero a) ∙ equality))
    at-admissible (a ∷ b ∷ w , valid , equality) = subst (Image k)
      (substCommSlice Raw Op (λ _ → rep) equality (rawWord (a ∷ b ∷ w)))
      (cast-image equality _ (subst (Image k) (sym (pieces .snd)) (lower-image (pieces .fst))))
      where
      pieces = pair-word a b w valid (subst (_≤ n) (sym equality) ≤-refl)

    sum-images : (xs : List (Adm n)) → Image k (sumAdm xs)
    sum-images [] = zero-image k n
    sum-images (x ∷ xs) = plus-image _ _ (at-admissible x) (sum-images xs)

  opaque
    every-coefficient : (x : Op n) → Image k x
    every-coefficient x = Dual.Finite.choose-image finiteOp k x
      (PT.map (λ { (xs , path) → subst (Image k) path (sum-images xs) }) (coverage x))

opaque
  top-row : (j : ℕ) → 2 ≤ j → RowExact j j
  top-row zero high = E.rec (¬-<-zero high)
  top-row (suc j) high d degree x in-ideal =
    uncast-image grade x (At.every-coefficient j (pred-≤-pred high) (subst Op grade x))
    where
    grade : d ≡ suc (pow2 (suc j))
    grade = inj-+m {m = pow2 (suc j)} degree
