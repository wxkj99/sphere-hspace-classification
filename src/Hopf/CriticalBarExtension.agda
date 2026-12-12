module Hopf.CriticalBarExtension where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation using (fold≤; Op; zeroOp)
open import Hopf.CycleModule using (L)
open import Hopf.ActionLaws using (plusH; zeroH; zero-cast)
import Hopf.PrimaryFiber as S
import Hopf.BarLinearity as B
import Hopf.RelationGenerationCore as G
import Hopf.FiberRestriction as F

private
  module Prefix {X : Type} (n j : ℕ) (v : (l : ℕ) → l ≤ j → S.H n X) where
    P : ℕ → Type
    P k = (w : (l : ℕ) → l ≤ k → S.H n X)
      → (∀ l hk hj → w l hk ≡ v l hj)
      → (∀ l hk → ¬ (l ≤ j) → w l hk ≡ zeroH n)
      → fold≤ k (plusH n) w ≡ fold≤ j (plusH n) v

    go : ∀ r → P (r + j)
    go zero w inside outside = F.FoldMap.bounded (λ x → x)
      (plusH n) (plusH n) (λ _ _ → refl) j w v (λ l h → inside l h h)
    go (suc r) w inside outside = cong₂ (plusH n)
      (go r (λ l h → w l (≤-suc h)) (λ l h → inside l (≤-suc h))
        (λ l h → outside l (≤-suc h)))
      (outside _ ≤-refl (<-asym (suc-≤-suc ≤SumRight)))
      ∙ Coh.rUnitₕ n {G = ℤ/2} (fold≤ j (plusH n) v)

    trim : ∀ {k} → j ≤ k → P k
    trim (r , p) = subst P p (go r)

module At {X : Type} (j k q m : ℕ) (jk : j ≤ k) (x : B.Coords k m X) where
  private
    n = m + predℕ q
    xs : B.Coords j m X
    xs l h = x l (≤-trans h jk)
    module Small = B.Evaluate j q m xs
    module Big = B.Evaluate k q m x

  -- Extending a bar vector by zero gives exactly the old polynomial in
  -- the projected loop coordinates, including all transport witnesses.
  extends : (v : L j q) → Big.ev (G.extend jk v) ≡ Small.ev v
  extends v = Prefix.trim n j (λ l h → Small.term v l h (≤Dec (pow2 l) q)) jk
    (λ l h → Big.term (G.extend jk v) l h (≤Dec (pow2 l) q)) inside outside
    where
    coordinate : ∀ l hk hj d p → G.extend jk v l hk d p ≡ v l hj d p
    coordinate l hk hj d p with ≤Dec l j
    ... | no bad = Empty.rec (bad hj)
    ... | yes h = cong (λ h → v l h d p) (isProp≤ h hj)

    inside′ : ∀ l hk hj D → Big.term (G.extend jk v) l hk D ≡ Small.term v l hj D
    inside′ l hk hj (no _) = refl
    inside′ l hk hj (yes d) = cong (subst (λ n → S.H n X) (B.index m l q d))
      (cong₂ (λ a z → S.act (predℕ (m + pow2 l)) (fst d) a z)
        (coordinate l hk hj (fst d) (snd d))
        (cong (x l) (isProp≤ hk (≤-trans hj jk))))

    inside : ∀ l hk hj → Big.term (G.extend jk v) l hk (≤Dec (pow2 l) q)
      ≡ Small.term v l hj (≤Dec (pow2 l) q)
    inside l hk hj = inside′ l hk hj (≤Dec (pow2 l) q)

    coordinate-zero : ∀ l hk → ¬ (l ≤ j) → ∀ d p → G.extend jk v l hk d p ≡ zeroOp
    coordinate-zero l hk bad d p with ≤Dec l j
    ... | yes h = Empty.rec (bad h)
    ... | no _ = refl

    outside′ : ∀ l hk → ¬ (l ≤ j) → ∀ D
      → Big.term (G.extend jk v) l hk D ≡ zeroH n
    outside′ l hk bad (no _) = refl
    outside′ l hk bad (yes d) = cong (λ a → subst (λ n → S.H n X) (B.index m l q d)
        (S.act (predℕ (m + pow2 l)) (fst d) a (x l hk))) (coordinate-zero l hk bad (fst d) (snd d))
      ∙ zero-cast (B.index m l q d)

    outside : ∀ l hk → ¬ (l ≤ j)
      → Big.term (G.extend jk v) l hk (≤Dec (pow2 l) q) ≡ zeroH n
    outside l hk bad = outside′ l hk bad (≤Dec (pow2 l) q)

bar-extends : ∀ j k q m (jk : j ≤ k) (v : L j q)
  → B.barL k q m (G.extend jk v)
    ≡ S.pull (m + predℕ q) (F.drop-loops j k m jk) (B.barL j q m v)
bar-extends j k q m jk v = At.extends j k q m jk (B.loopClasses k m) v
  ∙ sym (F.pull-barL j k q m jk v)
