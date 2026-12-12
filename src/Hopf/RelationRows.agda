{-# OPTIONS --safe #-}
module Hopf.RelationRows where

open import Cubical.Foundations.Prelude hiding (J; empty; fill)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-assoc; +-comm; inj-+m; discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2; pow2-mono)
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BarSplitting using (opSpace; C₁; module Act; scale-zero-boundary)
open import Hopf.ExpansionCoordinates using (plusCoords; boundary-plus; boundary-zero)
open import Hopf.RelationGenerationCore using (cell-at; cell-gone; restrict; fold-cong; split-boundary)
open import Hopf.RelationPeak using (peak; Clear)
open import Hopf.RelationDefinitions

-- Only these homogeneous slices of multiplication by Sq^(2^j) are
-- needed.  Ideal j contains rightmost Sq^(2^i) with i strictly below j.
-- For j=0 this is the zero ideal.  Clear removes exactly i=j−1.
Ideal : (j : ℕ) → ∀ {q} → Op q → Type
Ideal zero x = x ≡ zeroOp
Ideal (suc j) {q} x = Σ[ v ∈ L j q ] (boundary v ≡ x)

-- Separating a single row from its range lets height induction request
-- the top row as an independent, concrete algebraic obligation.
RowExact : (k j : ℕ) → Type
RowExact k j = (d : ℕ) → (p : d + pow2 j ≡ total k)
        → (x : Op d) → Ideal j (subst Op p (x *A Sq (pow2 j)))
        → Σ[ v ∈ L j d ] (Clear v × (boundary v ≡ x))

Colon : (k : ℕ) → Type
Colon k = (j : ℕ) → j < k → RowExact k j

CompleteColon : (k : ℕ) → Type
CompleteColon k = (j : ℕ) → j ≤ k → RowExact k j

private
  -- Changing the total degree after scaling must not disturb the
  -- boundary.  This spelling of 'at' agrees with Algebra.scaled.
  act : ∀ {j b c q} → b + c ≡ q → Op b → L j c → L j q
  act {b = b} {c} a w v l u d p with ≤Dec (pow2 l) c
  ... | no _ = zeroOp
  ... | yes (e , s) = subst Op (inj-+m {m = pow2 l}
    (sym (+-assoc b e (pow2 l)) ∙ cong (b +_) s ∙ a ∙ sym p)) (w *A v l u e s)

  act-closed : ∀ {j b c q} (a : b + c ≡ q) (w : Op b) (v : Cycle j c)
    → boundary (act a w (v .fst)) ≡ zeroOp
  act-closed {j} {b} {c} a w v = Cubical.Foundations.Prelude.J
    (λ q a → boundary (act a w (v .fst)) ≡ zeroOp)
    (cong (boundary {j} {b + c}) (λ i l u d p → same l u d p i) ∙ scale-zero-boundary w v) a
    where
    same : ∀ l u d p → act refl w (v .fst) l u d p ≡ Act.scale w (v .fst) l u d p
    same l u d p with ≤Dec (pow2 l) c
    ... | no _ = refl
    ... | yes (e , s) = cong (λ z → subst Op z (w *A v .fst l u e s)) (isSetℕ (b + e) d _ _)

  -- Vanishing above the current row, and restriction to its prefix.
  Above : ∀ {k q} j → L k q → Type
  Above j v = ∀ l u d p → j < l → v l u d p ≡ zeroOp

  take : ∀ {k q j} → j ≤ k → L k q → L j q
  take h v l u = v l (≤-trans u h)

  take-at : ∀ {k q j} (h : j ≤ k) (v : L k q) l (u : l ≤ j) (w : l ≤ k) d p
     → take h v l u d p ≡ v l w d p
  take-at h v l u w d p = cong (λ z → v l z d p) (isProp≤ _ _)

  boundary-take : ∀ {k q} (v : L k q) j (h : j ≤ k)
    → Above j v → boundary v ≡ boundary (take h v)
  boundary-take {k = k} {q} v j (r , e) high =
    Cubical.Foundations.Prelude.J (λ k e → (w : L k q) → Above j w → boundary w ≡ boundary (take (r , e) w))
      (aux r) e v high
    where
    aux : ∀ r (v : L (r + j) q) → Above j v → boundary v ≡ boundary (take (r , refl) v)
    aux zero v gone = cong boundary (λ i l p d s → v l (isProp≤ p (≤-trans p (0 , refl)) i) d s)
    aux (suc n) v gone = split-boundary v ∙ cong (boundary (restrict v) +A_) (cell-gone v (λ d p → gone _ _ d p (suc-≤-suc (n , refl))))
      ∙ Space.runit (opSpace q) (boundary (restrict v)) ∙ aux n (restrict v) (λ l u → gone l (≤-suc u))
      ∙ cong boundary (λ i l u d s → v l (isProp≤ (≤-suc (≤-trans u (n , refl))) (≤-trans u (suc n , refl)) i) d s)

  restricted : ∀ {j q} (v : L j q) → boundary v ≡ zeroOp
    → ∀ d (p : d + pow2 j ≡ q) → Ideal j (subst Op p (v j ≤-refl d p *A Sq (pow2 j)))
  restricted {zero} v closed d p = sym (cell-at v 0 ≤-refl d p) ∙ closed
  restricted {suc j} {q} v closed d p = restrict v , Space.recover (opSpace q) (boundary (restrict v))
    (boundaryCell v (suc j) ≤-refl) (sym (split-boundary v) ∙ closed) ∙ cell-at v (suc j) ≤-refl d p

module At (Z : NormalizedFamily) (k : ℕ) where
  T = total k
  module W = Space (C₁ k T)
  module A = Space (opSpace T)
  private
    atom : Coefficients k → J k → L k T
    atom = scaled Z
    atom-above : ∀ a t → Above (jOf t) (atom a t)
    atom-above a t l u d p high with ≤Dec l (jOf t) | ≤Dec (pow2 l) (weight t)
    ... | no _ | _ = refl
    ... | yes le | _ = E.rec (<-asym high le)

    atom-closed : ∀ a t → boundary (atom a t) ≡ zeroOp
    atom-closed a t = boundary-take (atom a t) _ (j≤k t) (atom-above a t)
      ∙ cong (boundary {jOf t} {T}) (λ i l u d p → coord l u d p i)
      ∙ act-closed (balance k t) (a t) z
      where
      z = cycles Z (iOf t) (jOf t) (i≤j t) (gap t)
      coord : ∀ l u d p → take (j≤k t) (atom a t) l u d p ≡ act (balance k t) (a t) (z .fst) l u d p
      coord l u d p with ≤Dec l (jOf t) | ≤Dec (pow2 l) (weight t)
      ... | no n | _ = E.rec (n u)
      ... | yes _ | no _ = refl
      ... | yes h | yes (e , s) = cong (λ x → subst Op degree (a t *A z .fst l x e s)) (isProp≤ h u)
        where
        b = bDegree k t
        degree = inj-+m {m = pow2 l} (sym (+-assoc b e (pow2 l)) ∙ cong (b +_) s ∙ balance k t ∙ sym p)

    -- All sums are pointwise, just as in relationSum.
    entry : ∀ (a : Coefficients k) i j → i ≤ j → j ≤ k → L k T
    entry a i j h p l u d s = pickJ k zeroOp (λ t → atom a t l u d s) i j h p
    row : ∀ a j → j ≤ k → L k T
    row a j p l u d s = fold≤ j _+A_ (λ i h → entry a i j h p l u d s)
    rows : ∀ a j → j ≤ k → L k T
    rows a j p l u d s = fold≤ j _+A_ (λ i h → row a i (≤-trans h p) l u d s)

    Good : ℕ → L k T → Type
    Good j w = Above j w × (boundary w ≡ zeroOp)
    sum-good : ∀ j v w → Good j v → Good j w → Good j (plusCoords v w)
    sum-good j v w (a , b) (c , e) = (λ l u d p high → cong₂ _+A_ (a l u d p high) (c l u d p high)
      ∙ Space.unit (opSpace d) zeroOp) , boundary-plus v w ∙ cong₂ _+A_ b e ∙ A.unit zeroOp

    row-good : ∀ a j p → Good j (row a j p)
    row-good a j p = go j (λ i h → entry a i j h p) cell
      where
      cell : ∀ i h → Good j (entry a i j h p)
      cell i h with discreteℕ j (suc i)
      ... | yes _ = (λ _ _ _ _ _ → refl) , boundary-zero k T
      ... | no g = atom-above a (pairJ i j h p g) , atom-closed a (pairJ i j h p g)
      go : ∀ n (f : (i : ℕ) → i ≤ n → L k T) → (∀ i h → Good j (f i h))
         → Good j (λ l u d s → fold≤ n _+A_ (λ i h → f i h l u d s))
      go zero f g = g 0 ≤-refl
      go (suc n) f g = sum-good j (λ l u d s → fold≤ n _+A_ (λ i h → f i (≤-suc h) l u d s))
        (f _ ≤-refl) (go n (λ i h → f i (≤-suc h)) (λ i h → g i (≤-suc h))) (g _ ≤-refl)

    -- Every use of a coefficient is local to its own row.
    Same : ℕ → Coefficients k → Coefficients k → Type
    Same j a b = ∀ t → jOf t ≡ j → a t ≡ b t
    row-same : ∀ a b j (p w : j ≤ k) → Same j a b → row a j p ≡ row b j w
    row-same a b j p w agree = row' ∙ cong (row b j) (isProp≤ p w)
      where
      coordinate : ∀ t → jOf t ≡ j → ∀ l u d s → atom a t l u d s ≡ atom b t l u d s
      coordinate t e l u d s with ≤Dec l (jOf t) | ≤Dec (pow2 l) (weight t)
      ... | no _ | _ = refl
      ... | yes _ | no _ = refl
      ... | yes h | yes (r , path) = cong (λ x → subst Op grade (x *A y)) (agree t e)
        where
        y = cycles Z (iOf t) (jOf t) (i≤j t) (gap t) .fst l h r path
        n = bDegree k t
        grade = inj-+m {m = pow2 l} (sym (+-assoc n r (pow2 l)) ∙ cong (n +_) path ∙ balance k t ∙ sym s)
      same : ∀ l u d s i h → entry a i j h p l u d s ≡ entry b i j h p l u d s
      same l u d s i h with discreteℕ j (suc i)
      ... | yes _ = refl
      ... | no g = coordinate (pairJ i j h p g) refl l u d s
      row' : row a j p ≡ row b j p
      row' z l u d s = fold-cong j _ _ (same l u d s) z

    -- Read a decomposition of the j-th coordinate as coefficients of
    -- z_ij. The cast is forced by the original bDegree formula.
    grade : ∀ t d → d + pow2 (jOf t) ≡ T → bDegree k t + pow2 (iOf t) ≡ d
    grade t d p = inj-+m {m = pow2 (jOf t)} (sym (+-assoc (bDegree k t) (pow2 (iOf t)) (pow2 (jOf t))) ∙ balance k t ∙ sym p)
    fill : ∀ {j d} → d + pow2 j ≡ T → L j d → Coefficients k → Coefficients k
    fill {j} {d} p v a t with discreteℕ (jOf t) j
    ... | no _ = a t
    ... | yes e = v (iOf t) (subst (iOf t ≤_) e (i≤j t)) (bDegree k t)
      (grade t d (cong (λ m → d + pow2 m) e ∙ p))

    hit : ∀ {j d} (p : d + pow2 j ≡ T) (v : L j d) a t (e : jOf t ≡ j) h s
      → fill p v a t ≡ v (iOf t) h (bDegree k t) s
    hit {j} p v a t e h s with discreteℕ (jOf t) j
    ... | no n = E.rec (n e)
    ... | yes z = cong₂ (λ u r → v (iOf t) u (bDegree k t) r) (isProp≤ _ _) (isSetℕ _ _ _ _)

    -- Leading term of each scaled normalized cycle, even when Agda's
    -- decision procedures choose different grade witnesses.
    top : ∀ a t d p → atom a t (jOf t) (j≤k t) d p
      ≡ subst Op (grade t d p) (a t *A Sq (pow2 (iOf t)))
    top a t d p with ≤Dec (jOf t) (jOf t) | ≤Dec (pow2 (jOf t)) (weight t)
    ... | no n | _ = E.rec (n ≤-refl)
    ... | yes _ | no n = E.rec (n (pow2 (iOf t) , refl))
    ... | yes h | yes x = cong₂ run (isProp≤ h ≤-refl) (isProp≤ x (pow2 i , refl))
      ∙ cong₂ (λ s w → subst Op s (a t *A w)) (isSetℕ _ _ _ _) (leading Z i j (i≤j t) (gap t))
      where
      i = iOf t
      j = jOf t
      b = bDegree k t
      run : j ≤ j → pow2 j ≤ weight t → Op d
      run h (r , s) = subst Op (inj-+m {m = pow2 j}
        (sym (+-assoc b r (pow2 j)) ∙ cong (b +_) s ∙ balance k t ∙ sym p))
        (a t *A cycles Z i j (i≤j t) (gap t) .fst j h r s)

    row-top : ∀ j (w : j ≤ k) d (p : d + pow2 j ≡ T) (v : L j d) → Clear v → ∀ a
      → row (fill p v a) j w j w d p ≡ boundary v
    row-top j w d p v clear a = fold-cong j _ _ cell
      where
      cell : ∀ i h → entry (fill p v a) i j h w j w d p ≡ boundaryCell v i h
      cell i h with discreteℕ j (suc i)
      ... | yes e = sym (vanish (≤Dec (pow2 i) d))
        where
        vanish : ∀ dec → boundaryTerm v i h dec ≡ zeroOp
        vanish (no _) = refl
        vanish (yes (r , s)) = cong (subst Op s) (cong (_*A Sq (pow2 i)) (clear i h r s e)
          ∙ Hopf.RelationGenerationCore.annihL {r} (Sq (pow2 i))) ∙ fromPathP (λ z → zeroOp {s z})
      ... | no g = top (fill p v a) t d p
        ∙ cong (λ x → subst Op (grade t d p) (x *A Sq (pow2 i))) (hit p v a t refl h (grade t d p))
        ∙ sym (cell-at v i h (bDegree k t) (grade t d p))
        where t = pairJ i j h w g

    miss : ∀ {j d} (p : d + pow2 j ≡ T) (v : L j d) a t → jOf t < j → fill p v a t ≡ a t
    miss {j} p v a t lt with discreteℕ (jOf t) j
    ... | no n = refl
    ... | yes e = E.rec (<-irrefl (subst (_< j) e lt))

    null : Coefficients k
    null _ = zeroOp

    assemble : ∀ j (w : suc j ≤ k) d (p : d + pow2 (suc j) ≡ T) (v : L (suc j) d) a
      → rows (fill p v a) (suc j) w ≡ plusCoords (rows a j (<-weaken w)) (row (fill p v null) (suc j) w)
    assemble j w d p v a = cong₂ plusCoords lowerPart upperPart
      where
      z : Coefficients k
      z _ = zeroOp
      b = fill p v a
      low : ∀ i (h : i ≤ j) → row b i (≤-trans (≤-suc h) w) ≡ row a i (≤-trans h (<-weaken w))
      low i h = row-same b a i _ _ (λ t e → miss p v a t (suc-≤-suc (subst (_≤ j) (sym e) h)))
      lowerPart : (λ l u x s → fold≤ j _+A_ (λ i h → row b i (≤-trans (≤-suc h) w) l u x s)) ≡ rows a j (<-weaken w)
      lowerPart r l u x s = fold-cong j _ _ (λ i h → cong (λ f → f l u x s) (low i h)) r
      upperPart : row b (suc j) (≤-trans ≤-refl w) ≡ row (fill p v z) (suc j) w
      upperPart = row-same b (fill p v z) _ _ _ agree
        where
        agree : Same (suc j) b (fill p v z)
        agree t e with discreteℕ (jOf t) (suc j)
        ... | yes _ = refl
        ... | no n = E.rec (n e)

    allzero : (v : L k T) → Above 0 v → (∀ u d p → v 0 u d p ≡ zeroOp) → v ≡ zeroL
    allzero v high low i zero u d p = low u d p i
    allzero v high low i (suc l) u d p = high _ u d p zero-<suc i

    below : ∀ j (v : L k T) → Above (suc j) v → (∀ u d p → v (suc j) u d p ≡ zeroOp) → Above j v
    below j v high low l u d p le with discreteℕ (suc j) l
    ... | yes e = subst (λ l → ∀ u d p → v l u d p ≡ zeroOp) e low u d p
    ... | no n = high l u d p (≤→< le n)

    Lookup : ∀ j → j ≤ k → L k T → Type
    Lookup j w x = Σ[ d ∈ ℕ ] Σ[ p ∈ d + pow2 j ≡ T ] Σ[ v ∈ L j d ] (Clear v × (boundary v ≡ x j w d p))

    lookup : Colon k → ∀ j (w : j < k) (x : L k T) → Good j x → Lookup j (<-weaken w) x
    lookup colon j w x (high , closed) = d , p , answer .fst , answer .snd .fst ,
      answer .snd .snd ∙ take-at h x j ≤-refl h d p
      where
      h = <-weaken w
      d = T ∸ pow2 j
      p : d + pow2 j ≡ T
      p = ≤-∸-+-cancel (≤-suc (pow2-mono (≤-trans (<-weaken w) ≤-sucℕ)))
      y = take h x
      answer = colon j w d p (y j ≤-refl d p)
        (restricted y (sym (boundary-take x j h high) ∙ closed) d p)

    result : ∀ j (w : j ≤ k) x → Lookup j w x → Type
    result j w x (d , p , v , _) = Σ[ a ∈ Coefficients k ] (rows a j w ≡ x) × Same j a (fill p v null)

    -- Descending elimination. The top row uses peak; each subsequent
    -- row uses only right multiplication exactness one degree at a time.
    residual : ∀ j (w : j ≤ k) (x : L k T) d (p : d + pow2 j ≡ T) (v : L j d)
       → Clear v → boundary v ≡ x j w d p → ∀ u e s → plusCoords x (row (fill p v null) j w) j u e s ≡ zeroOp
    residual j w x d p v c b u e s = subst
      (λ (h : pow2 j ≤ T) → ∀ r → x j r (h .fst) (h .snd) +A row a j w j r (h .fst) (h .snd) ≡ zeroOp)
      (isProp≤ (d , p) (e , s))
      (λ r → cong (λ y → x j y d p +A row a j w j y d p) (isProp≤ r w)
        ∙ cong (x j w d p +A_) (row-top j w d p v c null ∙ b) ∙ Space.double (opSpace d) (x j w d p)) u
      where a = fill p v null

    Solves : ℕ → Type
    Solves j = ∀ (w : j ≤ k) (x : L k T) → Good j x → (r : Lookup j w x) → result j w x r

    same-fill : ∀ {j d} (p : d + pow2 j ≡ T) (v : L j d) a → Same j (fill p v a) (fill p v null)
    same-fill {j} p v a t e with discreteℕ (jOf t) j
    ... | yes _ = refl
    ... | no n = E.rec (n e)

    advance : ∀ j → Colon k → Solves j → Solves (suc j)
    advance j colon ih w x good (d , p , v , clear , target) = finish (ih (<-weaken w) y g (lookup colon j w y g))
      where
      b = fill p v null
      z = row b (suc j) w
      y = plusCoords x z
      gone = sum-good (suc j) x z good (row-good b (suc j) w)
      g : Good j y
      g = below j y (gone .fst) (residual (suc j) w x d p v clear target) , gone .snd
      finish : result j (<-weaken w) y (lookup colon j w y g) → result (suc j) w x (d , p , v , clear , target)
      finish (a , eq , _) = fill p v a , path , same-fill p v a
        where
        path : rows (fill p v a) (suc j) w ≡ x
        path = assemble j w d p v a ∙ cong (λ t → plusCoords t z) eq
          ∙ sym (W.assoc x z z) ∙ cong (plusCoords x) (W.double z) ∙ W.runit x

    solve : Colon k → ∀ j → Solves j
    solve colon zero w x good (d , p , v , clear , target) = a , path , (λ _ _ → refl)
      where
      a = fill p v null
      z = row a 0 w
      path : rows a 0 w ≡ x
      path = cong (row a 0) (isProp≤ (≤-trans ≤-refl w) w) ∙ sym (W.recover x z
        (allzero (plusCoords x z) (sum-good 0 x z good (row-good a 0 w) .fst) (residual 0 w x d p v clear target)))
    solve colon (suc j) = advance j colon (solve colon j)

    row-end : ∀ a → relationSum Z a ≡ rows a k ≤-refl
    row-end a i l u d p = fold-cong k _ _ (λ j w → cong (λ y → row a j y l u d p)
      (isProp≤ w (≤-trans w ≤-refl))) i

  prefixSum : Coefficients k → ∀ j → j ≤ k → L k T
  prefixSum = rows

  -- Generating a prefix cycle in the same total degree also supplies
  -- the homogeneous expansion needed by height induction.
  from-colon-cycle : Colon k → ∀ j (w : j < k) (v : Cycle j T)
    → Σ[ a ∈ Coefficients k ] (prefixSum a j (<-weaken w) ≡ Hopf.RelationGenerationCore.extend (<-weaken w) (v .fst))
  from-colon-cycle col j w v = pack (solve col j (<-weaken w) x good (lookup col j w x good))
    where
    p = <-weaken w
    x = Hopf.RelationGenerationCore.extend p (v .fst)
    high : Above j x
    high l u d s h with ≤Dec l j
    ... | yes bad = E.rec (<-asym h bad)
    ... | no _ = refl
    same : take p x ≡ v .fst
    same i l h d s = at l h d s i
      where
      at : ∀ l h d s → take p x l h d s ≡ v .fst l h d s
      at l h d s with ≤Dec l j
      ... | yes u = cong (λ r → v .fst l r d s) (isProp≤ u h)
      ... | no bad = E.rec (bad h)
    good : Good j x
    good = high , boundary-take x j p high ∙ cong boundary same ∙ v .snd
    pack : result j p x (lookup col j w x good) → _
    pack (a , eq , _) = a , eq

  -- The same descending elimination works at the last row once its
  -- coefficient has been decomposed.  No special choice of the input
  -- cycle, or of its normalizing family, is used here.
  from-top-decomposition : Colon k → ∀ j (w : j ≤ k) (v : Cycle j T)
    → ∀ d (p : d + pow2 j ≡ T) (u : L j d) → Clear u
    → boundary u ≡ v .fst j ≤-refl d p
    → Σ[ a ∈ Coefficients k ] (prefixSum a j w ≡ Hopf.RelationGenerationCore.extend w (v .fst))
  from-top-decomposition col j w v d p u clear top = pack (solve col j w x good input)
    where
    x = Hopf.RelationGenerationCore.extend w (v .fst)
    high : Above j x
    high l h e s above with ≤Dec l j
    ... | yes small = E.rec (<-asym above small)
    ... | no _ = refl
    same : take w x ≡ v .fst
    same i l h e s = at l h e s i
      where
      at : ∀ l h e s → take w x l h e s ≡ v .fst l h e s
      at l h e s with ≤Dec l j
      ... | yes small = cong (λ r → v .fst l r e s) (isProp≤ small h)
      ... | no bad = E.rec (bad h)
    good : Good j x
    good = high , boundary-take x j w high ∙ cong boundary same ∙ v .snd
    input : Lookup j w x
    input = d , p , u , clear , top
      ∙ sym (cong (λ z → z j ≤-refl d p) same)
      ∙ take-at w x j ≤-refl w d p
    pack : result j w x input → _
    pack (a , eq , _) = a , eq

  from-complete-cycle : CompleteColon k → ∀ j (w : j ≤ k) (v : Cycle j T)
    → Σ[ a ∈ Coefficients k ] (prefixSum a j w ≡ Hopf.RelationGenerationCore.extend w (v .fst))
  from-complete-cycle col j w v = finish (col j w d p (v .fst j ≤-refl d p)
    (restricted (v .fst) (v .snd) d p))
    where
    d = T ∸ pow2 j
    p : d + pow2 j ≡ T
    p = ≤-∸-+-cancel (≤-suc (pow2-mono (≤-trans w ≤-sucℕ)))
    finish : Σ[ u ∈ L j d ] (Clear u × (boundary u ≡ v .fst j ≤-refl d p)) → _
    finish (u , clear , top) = from-top-decomposition (λ i h → col i (<-weaken h)) j w v d p u clear top

  from-colon : ∀ high → Colon k → BRelation Z k high
  from-colon high colon = assemblePeak (peak k high)
    where
    h = pow2 k
    d = suc h
    t = distinguished k high
    bit = distinguishedDegree k high
    good : Good k zeroL
    good = (λ _ _ _ _ _ → refl) , boundary-zero k T
    assemblePeak : Hopf.RelationPeak.Peak k h → BRelation Z k high
    assemblePeak (v , closed , clear , indec) = finish (solve colon k ≤-refl zeroL good r)
      where
      r : Lookup k ≤-refl zeroL
      r = d , refl , v , clear , closed
      finish : result k ≤-refl zeroL r → BRelation Z k high
      finish (a , ok , agree) = record
        { coeff = a
        ; vanishes = row-end a ∙ ok
        ; indecomposable = subst (λ x → ModSquare x (Sq h)) (sym align) indec
        }
        where
        g = grade t d refl
        move : ∀ n (e : n ≡ h) (p : n + 1 ≡ d) → subst Op e (v 0 zero-≤ n p) ≡ v 0 zero-≤ h (+-comm h 1)
        move n e p = fromPathP (λ i → v 0 zero-≤ (e i)
          (isProp→PathP (λ i → isSetℕ (e i + 1) d) p (+-comm h 1) i))
        align : subst Op bit (a t) ≡ v 0 zero-≤ h (+-comm h 1)
        align = cong (subst Op bit) (agree t refl ∙ hit refl v null t refl zero-≤ g) ∙ move (bDegree k t) bit g

derive : ((k : ℕ) → 3 ≤ k → Colon k) → B
derive col Z k high = At.from-colon Z k high (col k high)
