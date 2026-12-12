{-# OPTIONS --safe #-}
module Hopf.ExpansionCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order hiding (lt)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.ExplicitRightIdeal using (Expansion; none; term; realize)

private
  unit : ∀ {n} (x : Op n) → zeroOp +A x ≡ x
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aUnit a))
  comm : ∀ {n} (x y : Op n) → x +A y ≡ y +A x
  comm = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ a b → Q.eq/ _ _ (aComm a b))
  runit : ∀ {n} (x : Op n) → x +A zeroOp ≡ x
  runit x = comm x zeroOp ∙ unit x
  assoc : ∀ {n} (x y z : Op n) → x +A (y +A z) ≡ (x +A y) +A z
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (aAssoc a b c))
  cancel : ∀ {n} (x : Op n) → x +A x ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (char2 a))
  dist : ∀ {d r} (x y : Op d) (z : Op r) → (x +A y) *A z ≡ (x *A z) +A (y *A z)
  dist = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (distR a b c))
  annih : ∀ {d r} (z : Op r) → zeroOp {d} *A z ≡ zeroOp
  annih {d} z = cong (_*A z) (sym (cancel (zeroOp {d}))) ∙ dist zeroOp zeroOp z ∙ cancel (zeroOp {d} *A z)
  cast0 : ∀ {k n} (p : k ≡ n) → subst Op p zeroOp ≡ zeroOp
  cast0 p = fromPathP (λ i → zeroOp {p i})
  cast+ : ∀ {k n} (p : k ≡ n) (x y : Op k) → subst Op p (x +A y) ≡ subst Op p x +A subst Op p y
  cast+ p x y = fromPathP (λ i → subst-filler Op p x i +A subst-filler Op p y i)

  Cells : ℕ → ℕ → Type
  Cells j n = (u : ℕ) → u ≤ j → Op n

  fold0 : ∀ {n} j (f : Cells j n) → (∀ u h → f u h ≡ zeroOp) → fold≤ j _+A_ f ≡ zeroOp
  fold0 zero f z = z 0 ≤-refl
  fold0 (suc j) f z = cong₂ _+A_ (fold0 j _ (λ u h → z u (≤-suc h))) (z _ ≤-refl) ∙ unit _

  -- The finite fold contains t exactly once, including t = 0 and t = j.
  foldHit : ∀ {n} j t (f : Cells j n) (x : Op n) → t ≤ j
    → (∀ u h → t ≡ u → f u h ≡ x) → (∀ u h → ¬ (t ≡ u) → f u h ≡ zeroOp)
    → fold≤ j _+A_ f ≡ x
  foldHit zero t f x le on off = on 0 ≤-refl (≤0→≡0 le)
  foldHit (suc j) t f x le on off with discreteℕ t (suc j)
  ... | yes e = cong₂ _+A_ (fold0 j _ (λ u h → off u (≤-suc h)
                      (λ p → <-irrefl (subst (_≤ j) (sym p ∙ e) h)))) (on _ ≤-refl e) ∙ unit x
  ... | no neq = cong₂ _+A_ (foldHit j t _ x (≤-suc-≢ le neq)
                      (λ u h → on u (≤-suc h)) (λ u h → off u (≤-suc h))) (off _ ≤-refl neq) ∙ runit x

  shuffle : ∀ {n} (a b c d : Op n) → (a +A b) +A (c +A d) ≡ (a +A c) +A (b +A d)
  shuffle a b c d = sym (assoc a b (c +A d)) ∙ cong (a +A_)
    (assoc b c d ∙ cong (_+A d) (comm b c) ∙ sym (assoc c b d)) ∙ assoc a c (b +A d)

  fold+ : ∀ {n} j (f g h : Cells j n) → (∀ u le → f u le ≡ g u le +A h u le)
    → fold≤ j _+A_ f ≡ fold≤ j _+A_ g +A fold≤ j _+A_ h
  fold+ zero f g h e = e 0 ≤-refl
  fold+ {n} (suc j) f g h e = cong₂ _+A_ (fold+ j (init f) (init g) (init h) (λ u le → e u (≤-suc le))) (e _ ≤-refl)
    ∙ shuffle (fold≤ j _+A_ (init g)) (fold≤ j _+A_ (init h)) (g (suc j) ≤-refl) (h (suc j) ≤-refl)
    where
    init : Cells (suc j) n → Cells j n
    init v u le = v u (≤-suc le)

zeroCoords : ∀ {j n} → L j n
zeroCoords u h d q = zeroOp

plusCoords : ∀ {j n} → L j n → L j n → L j n
plusCoords x y u h d q = x u h d q +A y u h d q

-- A coefficient in grade k at row t. The degree balance is needed only
-- when interpreting it as a boundary term, not for the pointwise lookup.
singleton : ∀ {j n} t k → Op k → L j n
singleton t k w u h d q with discreteℕ t u | discreteℕ k d
... | yes _ | yes e = subst Op e w
... | _ | _ = zeroOp

singleton-hit : ∀ {j n} t k (w : Op k) (h : t ≤ j) (q : k + pow2 t ≡ n)
  → singleton t k w t h k q ≡ w
singleton-hit t k w h q with discreteℕ t t | discreteℕ k k
... | yes _ | yes e = cong (λ s → subst Op s w) (isSetℕ _ _ e refl) ∙ substRefl {B = Op} w
... | yes _ | no ne = E.rec (ne refl)
... | no ne | _ = E.rec (ne refl)

singleton-miss : ∀ {j n} t k (w : Op k) u (h : u ≤ j) d (q : d + pow2 u ≡ n)
  → ¬ (t ≡ u) → singleton t k w u h d q ≡ zeroOp
singleton-miss t k w u h d q neq with discreteℕ t u | discreteℕ k d
... | yes e | _ = E.rec (neq e)
... | no _ | _ = refl

private
  cell0 : ∀ {j n} (v : L j n) u (h : u ≤ j) → (∀ d q → v u h d q ≡ zeroOp)
    → boundaryCell v u h ≡ zeroOp
  cell0 {n = n} v u h e with ≤Dec (pow2 u) n
  ... | no _ = refl
  ... | yes (d , p) = cong (subst Op p) (cong (_*A Sq (pow2 u)) (e d p) ∙ annih (Sq (pow2 u))) ∙ cast0 p

  -- Deciding whether a row exists can choose a different proof of its
  -- degree balance; the entire pair (degree, balance) lies in a proposition.
  cellAt : ∀ {j n} (v : L j n) u (h : u ≤ j) d (p : d + pow2 u ≡ n)
    → boundaryCell v u h ≡ subst Op p (v u h d p *A Sq (pow2 u))
  cellAt {n = n} v u h d p with ≤Dec (pow2 u) n
  ... | no bad = E.rec (bad (d , p))
  ... | yes a = cong (λ b → subst Op (b .snd) (v u h (b .fst) (b .snd) *A Sq (pow2 u)))
                     (isProp≤ a (d , p))

  cell+ : ∀ {j n} (v w : L j n) u (h : u ≤ j)
    → boundaryCell (plusCoords v w) u h ≡ boundaryCell v u h +A boundaryCell w u h
  cell+ {n = n} v w u h with ≤Dec (pow2 u) n
  ... | no _ = sym (unit zeroOp)
  ... | yes (d , p) = cong (subst Op p) (dist (v u h d p) (w u h d p) (Sq (pow2 u))) ∙ cast+ p (v u h d p *A Sq (pow2 u)) (w u h d p *A Sq (pow2 u))

boundary-zero : ∀ j n → boundary (zeroCoords {j} {n}) ≡ zeroOp
boundary-zero j n = fold0 j _ (λ u h → cell0 zeroCoords u h (λ _ _ → refl))

boundary-plus : ∀ {j n} (v w : L j n) → boundary (plusCoords v w) ≡ boundary v +A boundary w
boundary-plus {j} v w = fold+ j _ _ _ (cell+ v w)

boundary-singleton : ∀ {j n} t k (w : Op k) (le : t ≤ j) (p : k + pow2 t ≡ n)
  → boundary (singleton {j} {n} t k w) ≡ subst Op p (w *A Sq (pow2 t))
boundary-singleton {j} {n} t k w le p = foldHit j t (boundaryCell v) _ le on
  (λ u h neq → cell0 v u h (λ d q → singleton-miss t k w u h d q neq))
  where
  v : L j n
  v = singleton t k w
  on : ∀ u (h : u ≤ j) → t ≡ u → boundaryCell v u h ≡ subst Op p (w *A Sq (pow2 t))
  on u h e = J (λ u _ → (h : u ≤ j) → boundaryCell v u h ≡ subst Op p (w *A Sq (pow2 t)))
               (λ h → cellAt v t h k p ∙ cong (λ z → subst Op p (z *A Sq (pow2 t))) (singleton-hit t k w h p)) e h

-- Repeated row indices are added, not overwritten.
coordinates : ∀ {j n} → Expansion j n → L j n
coordinates none = zeroCoords
coordinates (term {k} t lt p w e) = plusCoords (singleton t k w) (coordinates e)

boundary-coordinates : ∀ {j n} (e : Expansion j n) → boundary (coordinates e) ≡ realize e
boundary-coordinates {j} {n} none = boundary-zero j n
boundary-coordinates (term {k} t lt p w e) = boundary-plus (singleton t k w) (coordinates e)
  ∙ cong₂ _+A_ (boundary-singleton t k w (<-weaken lt) p) (boundary-coordinates e)

top-coordinates : ∀ {j n} (e : Expansion j n) (h : j ≤ j) d (q : d + pow2 j ≡ n)
  → coordinates e j h d q ≡ zeroOp
top-coordinates none h d q = refl
top-coordinates {j} (term {k} t lt p w e) h d q = cong₂ _+A_
  (singleton-miss t k w j h d q (λ s → <-irrefl (subst (_< j) s lt)))
  (top-coordinates e h d q) ∙ unit zeroOp

-- Attach an arbitrary leading coefficient at the top row; the specialization
-- to a dyadic square below gives exactly the NormalizedFamily leading field.
leading+lower : ∀ {j k} → Op k → Expansion j (k + pow2 j) → L j (k + pow2 j)
leading+lower {j} {k} w e = plusCoords (singleton j k w) (coordinates e)

boundary-leading+lower : ∀ {j k} (w : Op k) (e : Expansion j (k + pow2 j))
  → boundary (leading+lower w e) ≡ (w *A Sq (pow2 j)) +A realize e
boundary-leading+lower {j} {k} w e = boundary-plus (singleton j k w) (coordinates e)
  ∙ cong₂ _+A_ (boundary-singleton j k w ≤-refl refl ∙ substRefl {B = Op} (w *A Sq (pow2 j))) (boundary-coordinates e)

top-leading+lower : ∀ {j k} (w : Op k) (e : Expansion j (k + pow2 j))
  → leading+lower w e j ≤-refl k refl ≡ w
top-leading+lower {j} {k} w e = cong₂ _+A_ (singleton-hit j k w ≤-refl refl) (top-coordinates e ≤-refl k refl) ∙ runit w

finish : ∀ i j (e : Expansion j (pow2 i + pow2 j)) → Sq (pow2 i) *A Sq (pow2 j) ≡ realize e
  → Σ[ z ∈ Cycle j (cycleDegree i j) ] (z .fst j ≤-refl (pow2 i) refl ≡ Sq (pow2 i))
finish i j e same = (leading+lower w e , boundary-leading+lower w e ∙ cong (_+A realize e) same ∙ cancel (realize e))
  , top-leading+lower w e
  where w = Sq (pow2 i)

