{-# OPTIONS --safe #-}
module Hopf.HeightCycleFirst where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; inj-+m; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2)
open import Hopf.ExpansionCoordinates
open import Hopf.BarSplitting using (module Act)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.HeightCycleFold using (fold-cong; module WithUnit)
import Hopf.SquareTwoTotal as T
open T using (Total; embed; embed-zero; embed-add; embed-cast; _⊞_; _⋆_)
import Hopf.HeightInductionMatrix as Matrix
import Hopf.HeightCycleExpansion as Coordinates
import Hopf.HeightInductionAdem as Adem
import Hopf.RelationGenerationCore as G

private
  fold-plus : ∀ k (f g : (r : ℕ) → r ≤ k → Total)
    → fold≤ k _⊞_ (λ r p → f r p ⊞ g r p) ≡ fold≤ k _⊞_ f ⊞ fold≤ k _⊞_ g
  fold-plus zero f g = refl
  fold-plus (suc k) f g = cong (_⊞ (f (suc k) ≤-refl ⊞ g (suc k) ≤-refl))
    (fold-plus k (λ r p → f r (≤-suc p)) (λ r p → g r (≤-suc p)))
    ∙ T.shuffle _ _ _ _

private
  firstAt : ∀ {j n} → L j n → Dec (1 ≤ n) → Total
  firstAt v (no _) = T.z
  firstAt v (yes (d , p)) = embed (v 0 zero-≤ d p)

first : ∀ {j n} → L j n → Total
first {n = n} v = firstAt v (≤Dec 1 n)

first-coordinate : ∀ {j n} (v : L j n) d (p : d + 1 ≡ n)
  → first v ≡ embed (v 0 zero-≤ d p)
first-coordinate {n = n} v d p with ≤Dec 1 n
... | no absent = E.rec (absent (d , p))
... | yes e = cong (λ z → embed (v 0 zero-≤ (fst z) (snd z))) (isProp≤ e (d , p))

first-cast : ∀ {j n m} (p : n ≡ m) (v : L j n)
  → first (subst (L j) p v) ≡ first v
first-cast {j} p v i = first {j} (subst-filler (L j) p v (~ i))

first-zero : ∀ j n → first (zeroCoords {j} {n}) ≡ T.z
first-zero j n with ≤Dec 1 n
... | no _ = refl
... | yes (d , p) = embed-zero d

first-plus : ∀ {j n} (v w : L j n)
  → first (plusCoords v w) ≡ first v ⊞ first w
first-plus {n = n} v w with ≤Dec 1 n
... | no _ = sym (T.unit T.z)
... | yes (d , p) = embed-add _ _

first-extend : ∀ {i j n} (le : i ≤ j) (v : L i n) → first (G.extend le v) ≡ first v
first-extend {i} {n = n} le v = choose (≤Dec 1 n)
  where
  coordinate : ∀ d p → G.extend le v 0 zero-≤ d p ≡ v 0 zero-≤ d p
  coordinate d p = refl
  choose : (choice : Dec (1 ≤ n)) → firstAt (G.extend le v) choice ≡ firstAt v choice
  choose (no _) = refl
  choose (yes (d , p)) = cong embed (coordinate d p)

first-singleton-zero : ∀ {j n} d (x : Op d) (p : d + 1 ≡ n)
  → first (singleton {j} {n} 0 d x) ≡ embed x
first-singleton-zero {j} {n} d x p = first-coordinate (singleton {j} {n} 0 d x) d p
  ∙ cong embed (singleton-hit {j} {n} 0 d x zero-≤ p)

first-singleton-miss : ∀ {j n} r d (x : Op d) → ¬ (r ≡ 0)
  → first (singleton {j} {n} r d x) ≡ T.z
first-singleton-miss {j} {n} r d x apart with ≤Dec 1 n
... | no _ = refl
... | yes (e , p) = cong embed (singleton-miss {j} {n} r d x 0 zero-≤ e p apart) ∙ embed-zero e

opaque
  first-scale : ∀ {j a n} (x : Op a) (v : L j n)
    → first (Act.scale x v) ≡ embed x ⋆ first v
  first-scale {j} {a} {n} x v with ≤Dec 1 (a + n)
  ... | no absent = sym (choose (≤Dec 1 n))
    where
    choose : (choice : Dec (1 ≤ n)) → embed x ⋆ firstAt v choice ≡ T.z
    choose (no _) = refl
    choose (yes le) = E.rec (absent (≤-trans le ≤SumRight))
  ... | yes (d , p) = choose (≤Dec 1 n)
    where
    choose : (choice : Dec (1 ≤ n))
      → embed (Act.at x v 0 zero-≤ d p choice) ≡ embed x ⋆ firstAt v choice
    choose (no _) = embed-zero d
    choose (yes (e , s)) = embed-cast
      (inj-+m {m = 1} (sym (+-assoc a e 1) ∙ cong (a +_) s ∙ sym p)) (x *A v 0 zero-≤ e s)

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  module M = Matrix.At j large Z
  module C = Coordinates.At j large Z
  module D = Adem.Height j large
  h₂ = pow2 (suc j)
  module Fold = WithUnit T.z _⊞_ T.unit (Space.runit T.space)

  oldOf : ∀ {n} → M.Target n → Total
  oldOf (M.old v) = first v
  oldOf M.star = T.z
  oldOf (M.sum v w) = oldOf v ⊞ oldOf w
  oldOf (M.scale a v) = embed a ⋆ oldOf v
  oldOf M.nil = T.z

  old-cast : ∀ {n m} (p : n ≡ m) (v : M.Target n)
    → oldOf (subst M.Target p v) ≡ oldOf v
  old-cast p v i = oldOf (subst-filler M.Target p v (~ i))

  opaque
    old-first : ∀ {n} (v : M.Target n) → first (C.oldPart v) ≡ oldOf v
    old-first (M.old v) = refl
    old-first M.star = first-zero j (pow2 j + h₂)
    old-first (M.sum v w) = first-plus (C.oldPart v) (C.oldPart w)
      ∙ cong₂ _⊞_ (old-first v) (old-first w)
    old-first (M.scale a v) = first-scale a (C.oldPart v) ∙ cong (embed a ⋆_) (old-first v)
    old-first {n} M.nil = first-zero j n

  cellAt : ∀ {n} → L (suc j) n → ∀ r → r ≤ suc j → Dec (pow2 r ≤ n) → Total
  cellAt v r le (no _) = T.z
  cellAt v r le (yes (d , p)) = embed (v r le d p) ⋆ oldOf (M.row r le)

  old-cell : ∀ {n} (v : L (suc j) n) r le
    → oldOf (M.cell v r le) ≡ cellAt v r le (≤Dec (pow2 r) n)
  old-cell {n} v r le with ≤Dec (pow2 r) n
  ... | no _ = refl
  ... | yes (d , p) = old-cast (+-assoc d (pow2 r) h₂ ∙ cong (_+ h₂) p)
    (M.scale (v r le d p) (M.row r le))

  old-cell-at : ∀ {n} (v : L (suc j) n) r le d (p : d + pow2 r ≡ n)
    → oldOf (M.cell v r le) ≡ embed (v r le d p) ⋆ oldOf (M.row r le)
  old-cell-at {n} v r le d p = old-cell v r le ∙ choose (≤Dec (pow2 r) n)
    where
    choose : (choice : Dec (pow2 r ≤ n))
      → cellAt v r le choice ≡ embed (v r le d p) ⋆ oldOf (M.row r le)
    choose (no absent) = E.rec (absent (d , p))
    choose (yes e) = cong (λ a → embed (v r le (fst a) (snd a)) ⋆ oldOf (M.row r le))
      (isProp≤ e (d , p))

  old-cell-zero : ∀ {n} (v : L (suc j) n) r le
    → (∀ d p → v r le d p ≡ zeroOp) → oldOf (M.cell v r le) ≡ T.z
  old-cell-zero {n} v r le gone = old-cell v r le ∙ choose (≤Dec (pow2 r) n)
    where
    choose : (choice : Dec (pow2 r ≤ n)) → cellAt v r le choice ≡ T.z
    choose (no _) = refl
    choose (yes (d , p)) = cong (_⋆ oldOf (M.row r le))
      (cong embed (gone d p) ∙ embed-zero d)

  opaque
    U-old : ∀ {n} (v : L (suc j) n)
      → oldOf (M.U v) ≡ fold≤ (suc j) _⊞_ (λ r le → oldOf (M.cell v r le))
    U-old v = go (suc j) (M.cell v)
      where
      go : ∀ {n} k (f : (r : ℕ) → r ≤ k → M.Target n)
        → oldOf (fold≤ k M.sum f) ≡ fold≤ k _⊞_ (λ r le → oldOf (f r le))
      go zero f = refl
      go (suc k) f = cong (_⊞ oldOf (f (suc k) ≤-refl))
        (go k (λ r le → f r (≤-suc le)))

  private
    cell-plus : ∀ {n} (v w : L (suc j) n) r le
      → oldOf (M.cell (plusCoords v w) r le) ≡ oldOf (M.cell v r le) ⊞ oldOf (M.cell w r le)
    cell-plus {n} v w r le = old-cell (plusCoords v w) r le ∙ choose (≤Dec (pow2 r) n)
      ∙ sym (cong₂ _⊞_ (old-cell v r le) (old-cell w r le))
      where
      choose : (choice : Dec (pow2 r ≤ n))
        → cellAt (plusCoords v w) r le choice ≡ cellAt v r le choice ⊞ cellAt w r le choice
      choose (no _) = sym (T.unit T.z)
      choose (yes (d , p)) = cong (_⋆ oldOf (M.row r le)) (embed-add (v r le d p) (w r le d p))
        ∙ T.M.prodDistL+ (embed (v r le d p)) (embed (w r le d p)) (oldOf (M.row r le))

  opaque
    U-old-plus : ∀ {n} (v w : L (suc j) n)
      → oldOf (M.U (plusCoords v w)) ≡ oldOf (M.U v) ⊞ oldOf (M.U w)
    U-old-plus v w = U-old (plusCoords v w)
      ∙ fold-cong _⊞_ (suc j) _ _ (cell-plus v w)
      ∙ fold-plus (suc j) (λ r le → oldOf (M.cell v r le)) (λ r le → oldOf (M.cell w r le))
      ∙ sym (cong₂ _⊞_ (U-old v) (U-old w))

    U-old-singleton : ∀ {n} t d (x : Op d) (le : t ≤ suc j) (p : d + pow2 t ≡ n)
      → oldOf (M.U (singleton {suc j} {n} t d x)) ≡ embed x ⋆ oldOf (M.row t le)
    U-old-singleton {n} t d x le p = U-old v
      ∙ Fold.fold-hit (suc j) t _ _ le on
        (λ r bound apart → old-cell-zero v r bound (λ e q → singleton-miss t d x r bound e q apart))
      where
      v : L (suc j) n
      v = singleton t d x
      on : ∀ r bound → t ≡ r → oldOf (M.cell v r bound) ≡ embed x ⋆ oldOf (M.row t le)
      on r bound same = J (λ r _ → ∀ bound → oldOf (M.cell v r bound) ≡ embed x ⋆ oldOf (M.row t le))
        (λ bound → old-cell-at v t bound d p
          ∙ cong₂ _⋆_ (cong embed (singleton-hit t d x bound p))
            (cong (λ b → oldOf (M.row t b)) (isProp≤ bound le))) same bound

    row-zero : ∀ le → oldOf (M.row 0 le) ≡ embed (Sq h₂)
    row-zero le = first-coordinate M.old₀ h₂ (+-comm h₂ 1)
      ∙ embed-add _ _
      ∙ cong₂ _⊞_ (cong embed (singleton-hit {j} {suc h₂} 0 h₂ (Sq h₂) zero-≤ (+-comm h₂ 1)))
        (cong embed (singleton-miss {j} {suc h₂} j (suc (pow2 j)) D.c 0 zero-≤ h₂ (+-comm h₂ 1)
          (λ p → ¬-<-zero (subst (2 ≤_) p large))) ∙ embed-zero h₂)
      ∙ Space.runit T.space (embed (Sq h₂))

  private
    old-index-cast : ∀ {r s} (p : r ≡ s) (v : M.Target (pow2 r + h₂))
      → oldOf (subst (λ t → M.Target (pow2 t + h₂)) p v) ≡ oldOf v
    old-index-cast p v i = oldOf (subst-filler (λ t → M.Target (pow2 t + h₂)) p v (~ i))

  row-middle : ∀ le → oldOf (M.row j le) ≡ T.z
  row-middle le = by-index j large refl le
    where
    by-index : ∀ r → 2 ≤ r → r ≡ j → ∀ le → oldOf (M.row r le) ≡ T.z
    by-index zero high same le = E.rec (¬-<-zero high)
    by-index r@(suc _) high same le with discreteℕ r j
    ... | no absent = E.rec (absent same)
    ... | yes equal = old-index-cast (sym equal) M.star
