module Hopf.CriticalPrimaryLinear where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Hopf.AdemPresentation using (Op; _+A_; fold≤)
open import Hopf.ActionLaws using (zeroH; plusH; zero-plus; act-add)
import Hopf.PrimaryFiber as S

opaque
  cast-zero : ∀ {X : Type} m {r q} (p : r ≡ q) (a : Op r) (x : S.H m X)
    → S.act m r a x ≡ zeroH (m + r)
    → S.act m q (subst Op p a) x ≡ zeroH (m + q)
  cast-zero m {r} p a x killed = J
    (λ q p → S.act m q (subst Op p a) x ≡ zeroH (m + q))
    (cong (λ a → S.act m r a x) (substRefl {B = Op} a) ∙ killed) p

opaque
  sum-zero : ∀ {X : Type} m q (x : S.H m X)
    (k : ℕ) (f : (l : ℕ) → l ≤ k → Op q)
    → ((l : ℕ) (le : l ≤ k) → S.act m q (f l le) x ≡ zeroH (m + q))
    → S.act m q (fold≤ k _+A_ f) x ≡ zeroH (m + q)
  sum-zero m q x zero f killed = killed 0 ≤-refl
  sum-zero m q x (suc k) f killed = act-add m q (fold≤ k _+A_ (λ l le → f l (≤-suc le))) (f (suc k) ≤-refl) x
    ∙ cong₂ (plusH (m + q)) (sum-zero m q x k (λ l le → f l (≤-suc le)) (λ l le → killed l (≤-suc le)))
      (killed (suc k) ≤-refl) ∙ zero-plus (m + q)
