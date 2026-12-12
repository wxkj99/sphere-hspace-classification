module Hopf.ActionLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
import Hopf.PrimaryFiber as S
import Hopf.Algebra as A

zeroH : ∀ {X} n → S.H n X
zeroH n = E.0ₕ n {G = ℤ/2}

plusH : ∀ {X} n → S.H n X → S.H n X → S.H n X
plusH n = E._+ₕ_ {n = n} {G = ℤ/2}

zero-plus : ∀ {X} n → plusH {X} n (zeroH n) (zeroH n) ≡ zeroH n
zero-plus n = E.lUnitₕ n {G = ℤ/2} (zeroH n)

zero-cast : ∀ {X i j} (p : i ≡ j) → subst (λ n → S.H n X) p (zeroH i) ≡ zeroH j
zero-cast {X} p = fromPathP {A = λ t → S.H (p t) X} (λ t → zeroH {X} (p t))

pull-plus : ∀ {X Y} n (f : X → Y) (x y : S.H n Y)
          → plusH n (S.pull n f x) (S.pull n f y) ≡ S.pull n f (plusH n x y)
pull-plus n f = ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ _ → refl)

private
  align : ∀ m i j → (m + j) + i ≡ m + (i + j)
  align m i j = sym (+-assoc m j i) ∙ cong (m +_) (+-comm j i)

  raw : ∀ {r X} m → A.Raw r → S.H m X → S.H (m + r) X
  raw {r} m a = S.act m r Q.[ a ]

  raw-pull : ∀ {X Y r} m (a : A.Raw r) (f : X → Y) (x : S.H m Y)
           → raw m a (S.pull m f x) ≡ S.pull (m + r) f (raw m a x)
  raw-pull m A.nul f x = refl
  raw-pull m (A.sq r) f = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)
  raw-pull {r = r} m (A.add a b) f x = cong₂ (plusH (m + r)) (raw-pull m a f x) (raw-pull m b f x)
    ∙ pull-plus (m + r) f (raw m a x) (raw m b x)
  raw-pull {X} {Y} m (A.mul {i} {j} a b) f x = cong (subst (λ n → S.H n X) (align m i j))
    (cong (raw (m + j) a) (raw-pull m b f x) ∙ raw-pull (m + j) a f (raw m b x))
    ∙ substCommSlice (λ n → S.H n Y) (λ n → S.H n X) (λ n → S.pull n f)
        (align m i j) (raw (m + j) a (raw m b x))

  raw-zero : ∀ {X r} m (a : A.Raw r) → raw {X = X} m a (zeroH m) ≡ zeroH (m + r)
  raw-zero m A.nul = refl
  raw-zero m (A.sq r) t = ST.∣ (λ _ → S.s r m .snd t) ∣₂
  raw-zero {X} {r} m (A.add a b) = cong₂ (plusH (m + r)) (raw-zero {X} m a) (raw-zero {X} m b)
    ∙ zero-plus (m + r)
  raw-zero {X} m (A.mul {i} {j} a b) = cong (subst (λ n → S.H n X) (align m i j))
    (cong (raw (m + j) a) (raw-zero {X} m b) ∙ raw-zero {X} (m + j) a)
    ∙ zero-cast (align m i j)

act-pull : ∀ {X Y} m r (op : A.Op r) (f : X → Y) (x : S.H m Y)
         → S.act m r op (S.pull m f x) ≡ S.pull (m + r) f (S.act m r op x)
act-pull m r op f x = Q.elimProp {P = λ b → S.act m r b (S.pull m f x) ≡ S.pull (m + r) f (S.act m r b x)}
  (λ _ → ST.squash₂ _ _) (λ a → raw-pull m a f x) op

act-zero : ∀ {X} m r (op : A.Op r) → S.act {X} m r op (zeroH m) ≡ zeroH (m + r)
act-zero {X} m r = Q.elimProp (λ _ → ST.squash₂ _ _) (raw-zero {X} m)

act-add : ∀ {X} m r (a b : A.Op r) (x : S.H m X)
        → S.act m r (a A.+A b) x ≡ plusH (m + r) (S.act m r a x) (S.act m r b x)
act-add m r a b x = Q.elimProp2 {P = λ u v → S.act m r (u A.+A v) x ≡ plusH (m + r) (S.act m r u x) (S.act m r v x)}
  (λ _ _ → ST.squash₂ _ _) (λ _ _ → refl) a b

act-mul : ∀ {X} m i j (a : A.Op i) (b : A.Op j) (x : S.H m X)
        → S.act m (i + j) (a A.*A b) x ≡ subst (λ n → S.H n X) (align m i j)
            (S.act (m + j) i a (S.act m j b x))
act-mul {X} m i j a b x = Q.elimProp2 {P = λ u v → S.act m (i + j) (u A.*A v) x ≡ subst (λ n → S.H n X) (align m i j)
  (S.act (m + j) i u (S.act m j v x))} (λ _ _ → ST.squash₂ _ _) (λ _ _ → refl) a b

private
  cast-op-zero : ∀ {X} m {r t} (p : r ≡ t) (a : A.Op r) (x : S.H m X)
               → S.act m r a x ≡ zeroH (m + r)
               → S.act m t (subst A.Op p a) x ≡ zeroH (m + t)
  cast-op-zero m {r} p a x e = J (λ t h → S.act m t (subst A.Op h a) x ≡ zeroH (m + t))
    (cong (λ b → S.act m r b x) (substRefl {B = A.Op} a) ∙ e) p

-- Every positive right factor of a degree-d decomposable is in the gap.
-- This uses only pointedness of the remaining operations, not stability.
kills-products : ∀ {X} d (x : S.H d X)
               → ((j : ℕ) → 0 < j → j < d → (v : S.H (d + j) X) → v ≡ zeroH (d + j))
               → (ts : A.Products d) → S.act d d (A.value ts) x ≡ zeroH (d + d)
kills-products d x gap A.empty = refl
kills-products {X} d x gap (A.product {r} {s} p a b ts) =
  act-add d d (subst A.Op p (a A.*A b)) (A.value ts) x
  ∙ cong₂ (plusH (d + d))
      (cast-op-zero d p (a A.*A b) x product-zero) (kills-products d x gap ts)
  ∙ zero-plus (d + d)
  where
  i = suc r
  j = suc s
  inside : j < d
  inside = subst (j <_) p (suc-≤-suc (≤SumRight {n = j} {k = r}))
  right-zero = gap j (suc-≤-suc zero-≤) inside (S.act d j b x)
  product-zero : S.act d (i + j) (a A.*A b) x ≡ zeroH (d + (i + j))
  product-zero = act-mul d i j a b x
    ∙ cong (subst (λ n → S.H n X) (align d i j))
        (cong (S.act (d + j) i a) right-zero ∙ act-zero {X} (d + j) i a)
    ∙ zero-cast (align d i j)
