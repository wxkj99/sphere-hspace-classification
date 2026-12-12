module Hopf.CriticalLoopBar where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-suc; +-assoc; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (Dec; no; yes)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Hopf.CriticalEvaluationCore using (H; pull; act; restrict; ell; F; ΩB)
open import Hopf.CriticalEvaluationFiber using (LoopMap; Space)
open import Hopf.CriticalLoopMap using (module At)
open import Hopf.LoopingAction using (Gr; tag; tag-cast; untag; τ; τ-pull)
open import Hopf.LoopClassEvaluation using (module Calculation)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-pull; zero-cast)
open import Hopf.LiftIndependence using (pull-comp)
import Hopf.Algebra as A
import Hopf.BarLinearity as B
import Hopf.SecondaryExistence as C

private
  fold-related : ∀ {U V : Type} (R : U → V → Type) add plus
    → (∀ u u′ v v′ → R u v → R u′ v′ → R (add u u′) (plus v v′))
    → ∀ j (u : (l : ℕ) → l ≤ j → U) (v : (l : ℕ) → l ≤ j → V)
    → (∀ l h → R (u l h) (v l h)) → R (A.fold≤ j add u) (A.fold≤ j plus v)
  fold-related R add plus step zero u v agrees = agrees 0 ≤-refl
  fold-related R add plus step (suc j) u v agrees = step _ _ _ _
    (fold-related R add plus step j _ _ (λ l h → agrees l (≤-suc h))) (agrees (suc j) ≤-refl)

module Comparison (j m k : ℕ) (v : A.L j (suc k)) where
  open At j m
  private
    q = suc k
    T = m + k
    N = m + q
    U = ΩB j (suc m)
    V = typ X
    cast = subst (λ n → H n V) (+-suc m k)
    module Big = B.Evaluate j q (suc m) (B.loopClasses j (suc m))
    module Small = C.Coefficients j m

    R : H (suc T) U → H N V → Type
    R a b = pull (suc T) (fst E) a ≡ cast b

    step : ∀ a a′ b b′ → R a b → R a′ b′ → R (plusH (suc T) a a′) (plusH N b b′)
    step a a′ b b′ u u′ = sym (pull-plus (suc T) (fst E) a a′) ∙ cong₂ (plusH (suc T)) u u′
      ∙ sym (fromPathP {A = λ i → H (e i) V} (λ i → plusH (e i)
        (subst-filler (λ n → H n V) e b i) (subst-filler (λ n → H n V) e b′ i)))
      where e = +-suc m k

    pre : Gr U → Gr V
    pre (n , a) = tag n (pull n (fst E) a)

    -- After applying E, each desuspended (m+1+2^l)-coordinate
    -- becomes the projection from B(j,m), by the EM retraction.
    cell : ∀ l (h : l ≤ j) (d : Dec (A.pow2 l ≤ q)) → R (Big.term v l h d) (Small.term q v l h d)
    cell l h (no _) = sym (zero-cast (+-suc m k))
    cell l h (yes (d , p)) = untag (suc T)
      (cong pre (tag-cast (B.index (suc m) l q (d , p)) (act n d a x))
      ∙ cong (tag (n + d)) (sym (act-pull n d a (fst E) x)
        ∙ cong (act n d a) (cong ST.∣_∣₂ (funExt λ y → Iso.ret (Iso-EM-ΩEM+1 {G = ℤ/2} n) (y l h))))
      ∙ sym (tag-cast (+-suc m k) (Small.coord l h d p a) ∙ outer ∙ tag-cast path inner))
      where
      w = A.pow2 l
      n = m + w
      a = v l h d p
      x = B.loopClasses j (suc m) l h
      path = sym (+-assoc m w d) ∙ cong (m +_) (+-comm w d)
      inner : H (n + d) V
      inner = act n d a ST.∣ (λ y → y l h) ∣₂
      mid = subst (λ n → H n V) path inner
      outer : tag N (Small.coord l h d p a) ≡ tag (m + (d + w)) mid
      outer i = tag (m + p (~ i)) (subst-filler (λ t → H (m + t) V) p mid (~ i))

    bars : R (B.barL j q (suc m) v) (C.βClass j q m v)
    bars = fold-related R (plusH (suc T)) (plusH N) step j
      (λ l h → Big.term v l h (≤Dec (A.pow2 l) q)) (λ l h → Small.term q v l h (≤Dec (A.pow2 l) q))
      (λ l h → cell l h (≤Dec (A.pow2 l) q))

  -- Restriction commutes with looping on every class whose restriction
  -- is the indicated bar. No uniqueness hypothesis on the loop map.
  opaque
    stable : (e : LoopMap j m) → Compatible e → (η : H (suc T) (F j (suc m)))
      → restrict j (suc m) (suc T) η ≡ B.barL j q (suc m) v
      → restrict j m T (pull T (LoopMap.map e) (τ (Space j (suc m)) T η)) ≡ B.barL j q m v
    stable e cmp η r = pull-comp T (ell j m) (LoopMap.map e) θ
      ∙ cong (λ f → pull T f θ) (funExt cmp)
      ∙ sym (pull-comp T (fst (Ω→ E)) (fst (Ω→ ι′)) θ)
      ∙ cong (pull T (fst (Ω→ E))) (sym (τ-pull ι′ T η))
      ∙ sym (τ-pull E T (restrict j (suc m) (suc T) η))
      ∙ cong (τ X T) (cong (pull (suc T) (fst E)) r ∙ bars)
      ∙ Calculation.trans-total j m k v
      where
      θ : H T (typ (Ω (Space j (suc m))))
      θ = τ (Space j (suc m)) T η
