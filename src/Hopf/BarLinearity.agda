module Hopf.BarLinearity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; inj-+m; _+_; _∸_; predℕ; isSetℕ; discreteℕ; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.Algebra as A
open import Hopf.PrimaryFiber using (K; H; ΩB; act)
open import Hopf.ActionLaws using (zeroH; plusH; zero-plus; zero-cast; act-add; act-mul; act-zero)
import Hopf.RawCompatibility as RC
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (loop-factor-degree)

private
  -- Fold with its actual bounds, so the induction applies equally to the
  -- coordinate sum and to the two triangular sums in Theorem B.
  fold-map : ∀ {U V : Type} (f : U → V) (add : U → U → U) (plus : V → V → V)
    → (∀ x y → f (add x y) ≡ plus (f x) (f y)) → ∀ j
    → (v : (l : ℕ) → l ≤ j → U) (w : (l : ℕ) → l ≤ j → V)
    → (∀ l h → f (v l h) ≡ w l h) → f (A.fold≤ j add v) ≡ A.fold≤ j plus w
  fold-map f add plus hom zero v w agree = agree 0 ≤-refl
  fold-map f add plus hom (suc j) v w agree = hom _ _ ∙ cong₂ plus
    (fold-map f add plus hom j _ _ (λ l h → agree l (≤-suc h))) (agree (suc j) ≤-refl)

  foldJ-map : ∀ {U V : Type} (f : U → V) z z′ add plus
    → f z ≡ z′ → (∀ x y → f (add x y) ≡ plus (f x) (f y)) → ∀ k
    → (v : A.J k → U) (w : A.J k → V) → (∀ t → f (v t) ≡ w t)
    → f (A.foldJ k z add v) ≡ A.foldJ k z′ plus w
  foldJ-map f z z′ add plus fz hom k v w agree = fold-map f add plus hom k _ _ row
    where
    cell : ∀ i j h p → f (A.pickJ k z v i j h p) ≡ A.pickJ k z′ w i j h p
    cell i j h p with discreteℕ j (suc i)
    ... | yes _ = fz
    ... | no gap = agree (A.pairJ i j h p gap)
    row : ∀ j p → f (A.fold≤ j add (λ i h → A.pickJ k z v i j h p))
                 ≡ A.fold≤ j plus (λ i h → A.pickJ k z′ w i j h p)
    row j p = fold-map f add plus hom j _ _ (λ i h → cell i j h p)

  cast : ∀ {X : Type} {n n′ : ℕ} → n ≡ n′ → H n X → H n′ X
  cast {X} = subst (λ n → H n X)

  cast-plus : ∀ {X : Type} {n n′} (p : n ≡ n′) (x y : H n X)
    → cast p (plusH n x y) ≡ plusH n′ (cast p x) (cast p y)
  cast-plus {X} p x y = fromPathP (λ i → plusH (p i)
    (subst-filler (λ n → H n X) p x i) (subst-filler (λ n → H n X) p y i))

act-plus : ∀ {X : Type} n r (a : A.Op r) (x y : H n X)
  → act n r a (plusH n x y) ≡ plusH (n + r) (act n r a x) (act n r a y)
act-plus n r a x y = Q.elimProp {P = λ b → act n r b (plusH n x y) ≡ plusH (n + r) (act n r b x) (act n r b y)}
  (λ _ → ST.squash₂ _ _) (λ b → RC.additive n b x y) a

-- Any witness e + 2^l = q may be used; in particular the witness
-- returned by ≤Dec is shared with Algebra.scaled.
opaque
  index : ∀ m l q (d : pow2 l ≤ q) → predℕ (m + pow2 l) + d .fst ≡ m + predℕ q
  index m l q d = cong (predℕ (m + pow2 l) +_) (cong fst (isProp≤ d (q ∸ pow2 l , ≤-∸-+-cancel d)))
    ∙ loop-factor-degree m (pow2 l) q (pow2-positive l) d

Coords : ℕ → ℕ → Type → Type
Coords j m X = (l : ℕ) → l ≤ j → H (predℕ (m + pow2 l)) X

module Evaluate {X : Type} (j q m : ℕ) (x : Coords j m X) where
  n = m + predℕ q

  term : A.L j q → (l : ℕ) → l ≤ j → Dec (pow2 l ≤ q) → H n X
  term v l h (no _) = zeroH n
  term v l h (yes d) = cast (index m l q d)
    (act (predℕ (m + pow2 l)) (d .fst) (v l h (d .fst) (d .snd)) (x l h))

  ev : A.L j q → H n X
  ev v = A.fold≤ j (plusH n) (λ l h → term v l h (≤Dec (pow2 l) q))

loopCoord : ∀ n → (0ₖ {G = ℤ/2} n ≡ 0ₖ {G = ℤ/2} n) → K (predℕ n)
loopCoord zero _ = 0ₖ {G = ℤ/2} 0
loopCoord (suc n) = ΩEM+1→EM {G = ℤ/2} n

loopClasses : ∀ j m → Coords j m (ΩB j m)
loopClasses j m l h = ST.∣ (λ γ → loopCoord (m + pow2 l) (λ i → γ i l h)) ∣₂

barL : (j q m : ℕ) → A.L j q → H (m + predℕ q) (ΩB j m)
barL j q m = Evaluate.ev j q m (loopClasses j m)

private
  shuffle : ∀ {X : Type} n (a b c d : H n X) → plusH n (plusH n a b) (plusH n c d)
    ≡ plusH n (plusH n a c) (plusH n b d)
  shuffle n a b c d = sym (assoc a b (plusH n c d)) ∙ cong (plusH n a)
    (assoc b c d ∙ cong (λ v → plusH n v d) (E.commₕ n {G = ℤ/2} b c) ∙ sym (assoc c b d)) ∙ assoc a c (plusH n b d)
    where assoc = E.assocₕ n {G = ℤ/2}

  sum-zero : ∀ {X : Type} n j (v : (l : ℕ) → l ≤ j → H n X)
    → (∀ l h → v l h ≡ zeroH n) → A.fold≤ j (plusH n) v ≡ zeroH n
  sum-zero n zero v e = e 0 ≤-refl
  sum-zero n (suc j) v e = cong₂ (plusH n) (sum-zero n j _ (λ l h → e l (≤-suc h))) (e (suc j) ≤-refl) ∙ zero-plus n

  sum-plus : ∀ {X : Type} n j (u v w : (l : ℕ) → l ≤ j → H n X)
    → (∀ l h → u l h ≡ plusH n (v l h) (w l h))
    → A.fold≤ j (plusH n) u ≡ plusH n (A.fold≤ j (plusH n) v) (A.fold≤ j (plusH n) w)
  sum-plus n zero u v w e = e 0 ≤-refl
  sum-plus n (suc j) u v w e = cong₂ (plusH n) (sum-plus n j (init u) (init v) (init w) (λ l h → e l (≤-suc h))) (e (suc j) ≤-refl)
    ∙ shuffle n (A.fold≤ j (plusH n) (init v)) (A.fold≤ j (plusH n) (init w)) (v (suc j) ≤-refl) (w (suc j) ≤-refl)
    where init = λ (f : (l : ℕ) → l ≤ suc j → _) l h → f l (≤-suc h)

plusL : ∀ {j q} → A.L j q → A.L j q → A.L j q
plusL u v l h e s = u l h e s A.+A v l h e s

module Linear {X : Type} (j q m : ℕ) (x : Coords j m X) where
  open Evaluate j q m x

  ev-zero : ev (A.zeroL {j} {q}) ≡ zeroH n
  ev-zero = sum-zero n j _ (λ l h → go l h (≤Dec (pow2 l) q))
    where
    go : ∀ l h d → term (A.zeroL {j} {q}) l h d ≡ zeroH n
    go l h (no _) = refl
    go l h (yes d) = zero-cast {X} (index m l q d)

  ev-plus : ∀ (u v : A.L j q) → ev (plusL u v) ≡ plusH n (ev u) (ev v)
  ev-plus u v = sum-plus n j _ _ _ (λ l h → go l h (≤Dec (pow2 l) q))
    where
    go : ∀ l h d → term (plusL u v) l h d ≡ plusH n (term u l h d) (term v l h d)
    go l h (no _) = sym (zero-plus n)
    go l h (yes d) = cong (cast {X} (index m l q d))
      (act-add (predℕ (m + pow2 l)) (d .fst) (u l h _ (d .snd)) (v l h _ (d .snd)) (x l h))
      ∙ cast-plus (index m l q d) (act (predℕ (m + pow2 l)) (d .fst) (u l h _ (d .snd)) (x l h))
          (act (predℕ (m + pow2 l)) (d .fst) (v l h _ (d .snd)) (x l h))

module Relation {X : Type} (k m : ℕ) (x : Coords k m X) (Z : A.NormalizedFamily) (a : A.Coefficients k) where
  private
    q = A.total k
    open Evaluate k q m x
    open Linear k q m x
    z = A.zeroL {k} {q}
    +L = plusL {k} {q}
    scaled = A.scaled Z a
    pointwise : A.foldJ k z +L scaled ≡ A.relationSum Z a
    pointwise i l h e s = foldJ-map (λ (v : A.L k q) → v l h e s) z A.zeroOp +L A._+A_
      refl (λ _ _ → refl) k scaled (λ t → scaled t l h e s) (λ _ → refl) i

  scaled-sum-zero : A.relationSum Z a ≡ z → A.foldJ k (zeroH n) (plusH n) (λ t → ev (scaled t)) ≡ zeroH n
  scaled-sum-zero vanish = sym (foldJ-map ev z (zeroH n) +L (plusH n) ev-zero ev-plus k scaled _ (λ _ → refl))
    ∙ cong ev (pointwise ∙ vanish) ∙ ev-zero

private
  -- Work in the total space only for degree bookkeeping. Since ℕ is a
  -- set, a path with equal endpoint degrees gives an ordinary fiber path.
  module Graded (X : Type) where
    T = Σ ℕ (λ n → H n X)
    tag : ∀ n → H n X → T
    tag n x = n , x
    run : ∀ {r} → A.Op r → T → T
    run {r} a (n , x) = tag (n + r) (act n r a x)
    uncast : ∀ {n d} (p : n ≡ d) (x : H n X) → tag d (cast p x) ≡ tag n x
    uncast p x i = tag (p (~ i)) (subst-filler (λ n → H n X) p x (~ i))
    inj : ∀ n {x y : H n X} → tag n x ≡ tag n y → x ≡ y
    inj n {x} {y} p = subst (λ h → PathP (λ i → H (h i) X) x y)
      (isSetℕ n n (cong fst p) refl) (λ i → p i .snd)

-- Homogeneous product acts by composition even when the coefficient,
-- intermediate class, and output all use different proofs of their grades.
graded-product : ∀ {X : Type} n i e d n₁ n₂ (g : i + e ≡ d)
  (p : n + d ≡ n₂) (s : n + e ≡ n₁) (u : n₁ + i ≡ n₂)
  (a : A.Op i) (b : A.Op e) (x : H n X)
  → cast p (act n d (subst A.Op g (a A.*A b)) x) ≡ cast u (act n₁ i a (cast s (act n e b x)))
graded-product {X} n i e d n₁ n₂ g p s u a b x = inj n₂
  (uncast p (act n d (subst A.Op g (a A.*A b)) x)
  ∙ (λ t → run (subst-filler A.Op g (a A.*A b) (~ t)) (tag n x))
  ∙ cong (tag (n + (i + e))) (act-mul n i e a b x)
  ∙ uncast (sym (+-assoc n e i) ∙ cong (n +_) (+-comm e i)) (act (n + e) i a (act n e b x))
  ∙ sym (cong (run a) (uncast s (act n e b x)))
  ∙ sym (uncast u (act n₁ i a (cast s (act n e b x)))))
  where open Graded X

private
  module Prefix {X : Type} (n j : ℕ) (v : (l : ℕ) → l ≤ j → H n X) where
    P : ℕ → Type
    P k = (w : (l : ℕ) → l ≤ k → H n X)
      → (∀ l hk hj → w l hk ≡ v l hj)
      → (∀ l hk → ¬ (l ≤ j) → w l hk ≡ zeroH n)
      → A.fold≤ k (plusH n) w ≡ A.fold≤ j (plusH n) v

    go : ∀ r → P (r + j)
    go zero w inside outside = fold-map (λ z → z) (plusH n) (plusH n) (λ _ _ → refl) j w v (λ l h → inside l h h)
    go (suc r) w inside outside = cong₂ (plusH n)
      (go r (λ l h → w l (≤-suc h)) (λ l h → inside l (≤-suc h)) (λ l h → outside l (≤-suc h)))
      (outside _ ≤-refl (<-asym (suc-≤-suc ≤SumRight))) ∙ E.rUnitₕ n {G = ℤ/2} (A.fold≤ j (plusH n) v)
    trim : ∀ {k} → j ≤ k → P k
    trim (r , p) = subst P p (go r)

module Scale {X : Type} (k m : ℕ) (x : Coords k m X) (Z : A.NormalizedFamily) (a : A.Coefficients k) (t : A.J k) where
  private
    j = A.jOf t
    w = A.weight t
    b = A.bDegree k t
    q = A.total k
    n = m + predℕ w
    N = m + predℕ q
    v = A.cycles Z (A.iOf t) j (A.i≤j t) (A.gap t) .fst
    x′ : Coords j m X
    x′ l h = x l (≤-trans h (A.j≤k t))
    module Small = Evaluate j w m x′
    module Big = Evaluate k q m x

  polynomial : H n X
  polynomial = Small.ev v

  module At (grade : n + b ≡ N) where
    apply : H n X → H N X
    apply z = cast grade (act n b (a t) z)

    private
      plus : ∀ y z → apply (plusH n y z) ≡ plusH N (apply y) (apply z)
      plus y z = cong (cast {X} grade) (act-plus n b (a t) y z)
        ∙ cast-plus grade (act n b (a t) y) (act n b (a t) z)
      az : apply (zeroH n) ≡ zeroH N
      az = cong (cast {X} grade) (act-zero {X} n b (a t)) ∙ zero-cast {X} grade
      large : (l : ℕ) → l ≤ k → H N X
      large l hk = Big.term (A.scaled Z a t) l hk (≤Dec (pow2 l) q)
      small : (l : ℕ) → l ≤ j → H n X
      small l hj = Small.term v l hj (≤Dec (pow2 l) w)

      -- Split the two decisions at the level of Op, before applying act.
      -- Splitting them under the EM transports expands the whole action.
      prod-grade : ∀ l (dq : pow2 l ≤ q) (dw : pow2 l ≤ w) → b + dw .fst ≡ dq .fst
      prod-grade l dq dw = inj-+m {m = pow2 l} (sym (+-assoc b (dw .fst) (pow2 l))
        ∙ cong (b +_) (dw .snd) ∙ A.balance k t ∙ sym (dq .snd))

      form : ∀ l (dq : pow2 l ≤ q) → Dec (l ≤ j) → Dec (pow2 l ≤ w) → A.Op (dq .fst)
      form l dq (yes h) (yes dw) = subst A.Op (prod-grade l dq dw) (a t A.*A v l h _ (dw .snd))
      form _ _ (no _) _ = A.zeroOp
      form _ _ (yes _) (no _) = A.zeroOp

      reads-scaled : ∀ l hk (dq : pow2 l ≤ q) → A.scaled Z a t l hk (dq .fst) (dq .snd)
        ≡ form l dq (≤Dec l j) (≤Dec (pow2 l) w)
      reads-scaled l hk dq with ≤Dec l j | ≤Dec (pow2 l) w
      ... | yes _ | yes _ = refl
      ... | yes _ | no _ = refl
      ... | no _ | _ = refl

      valued : ∀ l → l ≤ k → Dec (pow2 l ≤ q) → Dec (l ≤ j) → Dec (pow2 l ≤ w) → H N X
      valued l hk (no _) _ _ = zeroH N
      valued l hk (yes dq) bound weight = cast (index m l q dq)
        (act (predℕ (m + pow2 l)) (dq .fst) (form l dq bound weight) (x l hk))

      unfolded : ∀ l hk D → Big.term (A.scaled Z a t) l hk D ≡ valued l hk D (≤Dec l j) (≤Dec (pow2 l) w)
      unfolded l hk (no _) = refl
      unfolded l hk (yes dq) = cong (λ op → cast {X} (index m l q dq) (act (predℕ (m + pow2 l)) (dq .fst) op (x l hk))) (reads-scaled l hk dq)

      inside′ : ∀ l hk hj D J W → valued l hk D J W ≡ apply (Small.term v l hj W)
      inside′ l hk hj (no nq) _ (no _) = sym az
      inside′ l hk hj (no nq) _ (yes dw) = Empty.rec (nq (≤-trans dw (b , A.balance k t)))
      inside′ l hk hj (yes dq) (no nj) _ = Empty.rec (nj hj)
      inside′ l hk hj (yes dq) (yes h) (no _) = zero-cast {X} (index m l q dq) ∙ sym az
      inside′ l hk hj (yes dq) (yes h) (yes dw) = graded-product c b e (dq .fst) n N (prod-grade l dq dw)
        (index m l q dq) (index m l w dw) grade (a t) (v l h e (dw .snd)) (x l hk)
        ∙ cong apply (cong (cast {X} (index m l w dw)) (cong₂ (λ op z → act c e op z)
            (cong (λ hj → v l hj e (dw .snd)) (isProp≤ h hj)) (cong (x l) (isProp≤ hk (≤-trans hj (A.j≤k t))))))
        where c = predℕ (m + pow2 l); e = dw .fst

      inside : ∀ l hk hj → large l hk ≡ apply (small l hj)
      inside l hk hj = unfolded l hk (≤Dec (pow2 l) q) ∙ inside′ l hk hj (≤Dec (pow2 l) q) (≤Dec l j) (≤Dec (pow2 l) w)

      outside′ : ∀ l hk → ¬ (l ≤ j) → ∀ D J W → valued l hk D J W ≡ zeroH N
      outside′ l hk nj (no _) _ _ = refl
      outside′ l hk nj (yes dq) (yes h) _ = Empty.rec (nj h)
      outside′ l hk nj (yes dq) (no _) _ = zero-cast {X} (index m l q dq)

      outside : ∀ l hk → ¬ (l ≤ j) → large l hk ≡ zeroH N
      outside l hk nj = unfolded l hk (≤Dec (pow2 l) q) ∙ outside′ l hk nj (≤Dec (pow2 l) q) (≤Dec l j) (≤Dec (pow2 l) w)

    scales : Big.ev (A.scaled Z a t) ≡ apply polynomial
    scales = Prefix.trim N j (λ l hj → apply (small l hj)) (A.j≤k t) large inside outside
      ∙ sym (fold-map apply (plusH n) (plusH N) plus j small (λ l h → apply (small l h)) (λ _ _ → refl))

-- Exactly the algebraic half of D1. The coordinates can belong to any
-- space, and grade can be the paths already used by the restriction sum.
action-sum-zero : ∀ {X : Type} k m (x : Coords k m X) (Z : A.NormalizedFamily)
  (a : A.Coefficients k) (grade : ∀ t → (m + predℕ (A.weight t)) + A.bDegree k t ≡ m + predℕ (A.total k))
  → A.relationSum Z a ≡ A.zeroL {k} {A.total k}
  → A.foldJ k (zeroH (m + predℕ (A.total k))) (plusH (m + predℕ (A.total k)))
      (λ t → Scale.At.apply k m x Z a t (grade t) (Scale.polynomial k m x Z a t))
    ≡ zeroH (m + predℕ (A.total k))
action-sum-zero k m x Z a grade vanish = cong (A.foldJ k (zeroH N) (plusH N))
  (funExt (λ t → sym (Scale.At.scales k m x Z a t (grade t)))) ∙ Relation.scaled-sum-zero k m x Z a vanish
  where N = m + predℕ (A.total k)
