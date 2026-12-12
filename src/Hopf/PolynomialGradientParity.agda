{-# OPTIONS --safe --cubical #-}
module Hopf.PolynomialGradientParity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-assoc; +-comm)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Relation.Nullary.Base using (¬_)
open import Cubical.Data.Bool.Base using (Bool; false; true; if_then_else_)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Hopf.PolynomialGradient as G
open G using (Mask; weight)

-- Split every ordinary exponent as 2k + b, without discarding k.
Exps : ℕ → Type
Exps = Vec ℕ

half : ℕ → ℕ
half 0 = 0
half 1 = 0
half (suc (suc n)) = suc (half n)

bit : ℕ → Bool
bit 0 = false
bit 1 = true
bit (suc (suc n)) = bit n

pack : ℕ → Bool → ℕ
pack zero false = 0
pack zero true = 1
pack (suc k) b = suc (suc (pack k b))

private
  half-pack : ∀ k b → half (pack k b) ≡ k
  half-pack zero false = refl
  half-pack zero true = refl
  half-pack (suc k) b = cong suc (half-pack k b)

  bit-pack : ∀ k b → bit (pack k b) ≡ b
  bit-pack zero false = refl
  bit-pack zero true = refl
  bit-pack (suc k) b = bit-pack k b

  pack-split : ∀ k → pack (half k) (bit k) ≡ k
  pack-split 0 = refl
  pack-split 1 = refl
  pack-split (suc (suc k)) = cong (λ x → suc (suc x)) (pack-split k)

  next-odd : ∀ k → suc (pack k false) ≡ pack k true
  next-odd zero = refl
  next-odd (suc k) = cong (λ x → suc (suc x)) (next-odd k)

join : ∀ {n} → Exps n → Mask n → Exps n
join [] [] = []
join (k ∷ e) (b ∷ s) = pack k b ∷ join e s

half-join : ∀ {n} (e : Exps n) s → map half (join e s) ≡ e
half-join [] [] = refl
half-join (k ∷ e) (b ∷ s) = cong₂ _∷_ (half-pack k b) (half-join e s)

bit-join : ∀ {n} (e : Exps n) s → map bit (join e s) ≡ s
bit-join [] [] = refl
bit-join (k ∷ e) (b ∷ s) = cong₂ _∷_ (bit-pack k b) (bit-join e s)

join-split : ∀ {n} (v : Exps n) → join (map half v) (map bit v) ≡ v
join-split [] = refl
join-split (k ∷ v) = cong₂ _∷_ (pack-split k) (join-split v)

evenDegree : ∀ {n} → (Fin n → ℕ) → Exps n → ℕ
evenDegree w [] = 0
evenDegree w (k ∷ e) = pack k false · w fz + evenDegree (λ i → w (fs i)) e

-- The ordinary dot product with the vector of variable weights.
degree : ∀ {n} → (Fin n → ℕ) → Exps n → ℕ
degree w [] = 0
degree w (k ∷ v) = k · w fz + degree (λ i → w (fs i)) v

private
  swap+ : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap+ a b c = +-assoc a b c ∙ cong (_+ c) (+-comm a b) ∙ sym (+-assoc b a c)

degree-join : ∀ {n} (w : Fin n → ℕ) e s → degree w (join e s) ≡ evenDegree w e + weight w s
degree-join w [] [] = refl
degree-join w (k ∷ e) (false ∷ s) = cong (t +_) (degree-join u e s) ∙ +-assoc t E S
  where u = λ i → w (fs i); t = pack k false · w fz; E = evenDegree u e; S = weight u s
degree-join w (k ∷ e) (true ∷ s) =
  cong₂ (λ k' a → k' · d + a) (sym (next-odd k)) (degree-join u e s)
  ∙ sym (+-assoc d t (E + S)) ∙ cong (d +_) (+-assoc t E S) ∙ swap+ d (t + E) S
  where u = λ i → w (fs i); d = w fz; t = pack k false · d; E = evenDegree u e; S = weight u s

degree-split : ∀ {n} (w : Fin n → ℕ) v → degree w v ≡ evenDegree w (map half v) + weight w (map bit v)
degree-split w v = cong (degree w) (sym (join-split v)) ∙ degree-join w (map half v) (map bit v)

module Ordinary {ℓ} (A : Type ℓ) (z : A) where
  private module S = G.Coeff A z

  Coefficients : ℕ → Type ℓ
  Coefficients n = Exps n → A

  Components : ℕ → Type ℓ
  Components n = Fin n → Coefficients n

  -- Coefficient of x^v in the usual formal partial over F₂: the
  -- source exponent vᵢ+1 contributes exactly when it is odd.
  δ : ∀ {n} → Fin n → Coefficients n → Coefficients n
  δ fz p (k ∷ v) = if bit k then z else p (suc k ∷ v)
  δ (fs i) p (k ∷ v) = δ i (λ u → p (k ∷ u)) v

  block : ∀ {n} → Coefficients n → Exps n → S.Poly n
  block p e s = p (join e s)

  δ-block : ∀ {n} (i : Fin n) p e s → block (δ i p) e s ≡ S.∂ i (block p e) s
  δ-block fz p (k ∷ e) (false ∷ s) =
    cong (λ b → if b then z else p (suc (pack k false) ∷ join e s)) (bit-pack k false)
    ∙ cong (λ k' → p (k' ∷ join e s)) (next-odd k)
  δ-block fz p (k ∷ e) (true ∷ s) =
    cong (λ b → if b then z else p (suc (pack k true) ∷ join e s)) (bit-pack k true)
  δ-block (fs i) p (k ∷ e) (b ∷ s) = δ-block i (λ u → p (pack k b ∷ u)) e s

  rows : ∀ {n} → Components n → Exps n → S.Form n
  rows f e i = block (f i) e

  potential : ∀ {n} → Components n → Coefficients n
  potential f v = S.potential (rows f (map half v)) (map bit v)

  block-potential : ∀ {n} (f : Components n) e s
                  → block (potential f) e s ≡ S.potential (rows f e) s
  block-potential f e s = cong₂ (λ t u → S.potential (rows f t) u) (half-join e s) (bit-join e s)

  integrate : ∀ {n} (f : Components n)
    → (∀ i j v → δ i (f j) v ≡ δ j (f i) v) → (∀ i v → δ i (f i) v ≡ z)
    → ∀ i v → δ i (potential f) v ≡ f i v
  integrate f c d i v = subst (λ u → δ i (potential f) u ≡ f i u) (join-split v)
    (at-block (map half v) (map bit v))
    where
    at-block : ∀ e s → δ i (potential f) (join e s) ≡ f i (join e s)
    at-block e s = δ-block i (potential f) e s
      ∙ cong (λ p → S.∂ i p s) (funExt (block-potential f e))
      ∙ S.integrate (rows f e)
          (λ j k t → sym (δ-block j (f k) e t) ∙ c j k (join e t) ∙ δ-block k (f j) e t)
          (λ j t → sym (δ-block j (f j) e t) ∙ d j (join e t)) i s

  -- One support lemma handles both finite polynomial blocks and grading.
  -- In particular there is no implicit claim that every coefficient
  -- function on ℕⁿ has finite support.
  preserve : ∀ {ℓ' n} (w : Fin n → ℕ) (f : Components n)
    (Good : Exps n → ℕ → A → Type ℓ') → (∀ e k → Good e k z)
    → (∀ i v → Good (map half v) (w i + weight w (map bit v)) (f i v))
    → ∀ v → Good (map half v) (weight w (map bit v)) (potential f v)
  preserve w f Good gz gf v = G.Graded.potential-graded A z (Good e) w (rows f e) (gz e)
    (λ i s → subst2 (λ t u → Good t (w i + weight w u) (f i (join e s)))
                     (half-join e s) (bit-join e s) (gf i (join e s))) (map bit v)
    where e = map half v

  -- Common box 0 ≤ vᵢ < 2N is preserved, so finite polynomial input
  -- gives a polynomial, not merely a formal power series.
  potential-bounded : ∀ {n} (N : ℕ) (f : Components n)
    → (∀ i v j → N ≤ lookup j (map half v) → f i v ≡ z)
    → ∀ v j → N ≤ lookup j (map half v) → potential f v ≡ z
  potential-bounded N f bounded = preserve (λ _ → 0) f
    (λ e _ a → ∀ j → N ≤ lookup j e → a ≡ z) (λ _ _ _ _ → refl) bounded

  -- If fᵢ has weighted degree Q-wᵢ, the potential has degree Q.
  -- Equality is written additively, so no truncated subtraction occurs.
  potential-homogeneous : ∀ {n} (w : Fin n → ℕ) (Q : ℕ) (f : Components n)
    → (∀ i v → ¬ w i + degree w v ≡ Q → f i v ≡ z)
    → ∀ v → ¬ degree w v ≡ Q → potential f v ≡ z
  potential-homogeneous w Q f homogeneous v bad = preserve w f
    (λ e k a → ¬ evenDegree w e + k ≡ Q → a ≡ z) (λ _ _ _ → refl)
    (λ i u outside → homogeneous i u (λ eq → outside (swap+ (evenDegree w (map half u))
      (w i) (weight w (map bit u)) ∙ cong (w i +_) (sym (degree-split w u)) ∙ eq)))
    v (λ eq → bad (degree-split w v ∙ eq))
