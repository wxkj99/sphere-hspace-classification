{-# OPTIONS --safe #-}
module Hopf.SquareOneParity where
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-suc; +-comm; +-assoc; +∸; ∸+; inj-m+)
open import Cubical.Data.Nat.Order hiding (lt; eq)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; ⊕-assoc; ⊕-comm; ⊕-invol; ⊕-identityʳ)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation using (choose₂)

c : ℕ → ℕ → ℕ → Bool
c a b u with ≤Dec (u + u) a | choose₂ (b ∸ suc u) (a ∸ (u + u))
... | yes _ | bit = bit
... | no _ | _ = false

at : ∀ r u b → c (r + (u + u)) b u ≡ choose₂ (b ∸ suc u) r
at r u b with ≤Dec (u + u) (r + (u + u))
... | no n = E.rec (n (r , refl))
... | yes _ = cong (choose₂ (b ∸ suc u)) (+∸ r (u + u))

off : ∀ a b u → a < u + u → c a b u ≡ false
off a b u lt with ≤Dec (u + u) a
... | no _ = refl
... | yes le = E.rec (<-asym lt le)

pascal² : ∀ n r → choose₂ (suc n) (suc (suc r)) ⊕ choose₂ n r
                 ≡ choose₂ (suc n) (suc r) ⊕ choose₂ n (suc (suc r))
pascal² n r = law (choose₂ n r) (choose₂ n (suc r)) (choose₂ n (suc (suc r)))
  where
  law : ∀ a b c → (b ⊕ c) ⊕ a ≡ (a ⊕ b) ⊕ c
  law a b c = ⊕-comm (b ⊕ c) a ∙ ⊕-assoc a b c

private
  preceding : ∀ u b → 0 < u + u → c (predℕ (u + u)) b u ≡ false
  preceding 0 b pos = E.rec (¬-<-zero pos)
  preceding (suc u) b pos = off (u + suc u) b (suc u) ≤-refl

  shift : ∀ r u → (r + (suc u + suc u)) ≡ suc (suc r) + (u + u)
  shift r u = cong (r +_) (cong suc (+-suc u u)) ∙ +-suc r (suc (u + u)) ∙ cong suc (+-suc r (u + u))

  short : ∀ r u b → (r < 2) → c (r + (u + u)) b (suc u) ≡ false
  short r u b h = off (r + (u + u)) b (suc u) (subst ((r + (u + u)) <_) (sym (shift 0 u)) (<-+-≤ h ≤-refl))

  down : ∀ v u → (v + suc (suc u)) ∸ suc u ≡ suc v
  down v u = cong (_∸ suc u) (+-suc v (suc u)) ∙ +∸ (suc v) (suc u)
  down' : ∀ v u → predℕ (v + suc (suc u)) ∸ suc u ≡ v
  down' v u = cong (λ n → predℕ n ∸ suc u) (+-suc v (suc u)) ∙ +∸ v (suc u)

  inner : ∀ r u v → c (suc r + (u + u)) (v + suc (suc u)) u
      ⊕ c (suc r + (u + u)) (v + suc (suc u)) (suc u)
      ≡ c (r + (u + u)) (v + suc (suc u)) u
      ⊕ c (suc r + (u + u)) (predℕ (v + suc (suc u))) u
  inner 0 u v = cong₂ _⊕_
    (at 1 u (v + suc (suc u)) ∙ cong (λ n → choose₂ n 1) (down v u))
    (short 1 u (v + suc (suc u)) ≤-refl)
    ∙ ⊕-identityʳ (choose₂ (suc v) 1) ∙ sym (cong₂ _⊕_ (at 0 u (v + suc (suc u))) (at 1 u (predℕ (v + suc (suc u))) ∙ cong (λ n → choose₂ n 1) (down' v u)))
  inner (suc r) u v = cong₂ _⊕_
    (at (suc (suc r)) u (v + suc (suc u)) ∙ cong (λ n → choose₂ n (suc (suc r))) (down v u))
    (cong (λ a → c a (v + suc (suc u)) (suc u)) (sym (shift r u))
      ∙ at r (suc u) (v + suc (suc u)) ∙ cong (λ n → choose₂ n r) (+∸ v (suc (suc u))))
    ∙ pascal² v r ∙ sym (cong₂ _⊕_
      (at (suc r) u (v + suc (suc u)) ∙ cong (λ n → choose₂ n (suc r)) (down v u))
      (at (suc (suc r)) u (predℕ (v + suc (suc u))) ∙ cong (λ n → choose₂ n (suc (suc r))) (down' v u)))

-- This is the coefficient identity for every non-extreme Adem row.
identity : ∀ a b u → 0 < a → suc a < b + b → c a b u ⊕ c a b (suc u)
          ≡ c (predℕ a) b u ⊕ c a (predℕ b) u
identity a b u pos hi with splitℕ-≤ (u + u) a
... | inr small = cong₂ _⊕_ (off a b u small) (off a b (suc u) (<≤-trans small (≤-+-≤ ≤-sucℕ ≤-sucℕ)))
    ∙ sym (cong₂ _⊕_ (off (predℕ a) b u (≤<-trans ≤-predℕ small)) (off a (predℕ b) u small))
... | inl (zero , e) = subst (λ a → c a b u ⊕ c a b (suc u) ≡ c (predℕ a) b u ⊕ c a (predℕ b) u) e
  (cong₂ _⊕_ (at 0 u b) (short 0 u b (suc-≤-suc zero-≤))
    ∙ sym (cong₂ _⊕_ (preceding u b (subst (0 <_) (sym e) pos)) (at 0 u (predℕ b))))
... | inl (suc r , e) = subst (λ a → c a b u ⊕ c a b (suc u) ≡ c (predℕ a) b u ⊕ c a (predℕ b) u) e
  (finish below)
  where
  below : suc (suc u) ≤ b
  below with splitℕ-≤ (suc (suc u)) b
  ... | inl le = le
  ... | inr lt = E.rec (<-irrefl (≤-trans hi (≤-trans (≤-+-≤ (pred-≤-pred lt) (pred-≤-pred lt)) room)))
    where
    room : suc u + suc u ≤ suc a
    room = subst (λ n → suc u + suc u ≤ n) (cong suc e)
      (subst (_≤ suc (suc r + (u + u))) (sym (shift 0 u))
        (suc-≤-suc (suc-≤-suc (r , refl))))
  finish : suc (suc u) ≤ b → _
  finish (v , p) = subst (λ b → c (suc r + (u + u)) b u ⊕ c (suc r + (u + u)) b (suc u)
      ≡ c (r + (u + u)) b u ⊕ c (suc r + (u + u)) (predℕ b) u) p (inner r u v)

private
  above : ∀ n r → n < r → choose₂ n r ≡ false
  above n zero h = E.rec (¬-<-zero h)
  above zero (suc r) h = refl
  above (suc n) (suc r) h = cong₂ _⊕_ (above n r (pred-≤-pred h)) (above n (suc r) (suc-< h))

  collect : ∀ u v → (v + v) + (u + u) ≡ (v + u) + (v + u)
  collect u v = sym (+-assoc v v (u + u)) ∙ cong (v +_)
    (+-assoc v u u ∙ cong (_+ u) (+-comm v u) ∙ sym (+-assoc u v u)) ∙ +-assoc v u (v + u)

  compare-halves : ∀ u b → u + u ≤ suc (b + b) → u ≤ b
  compare-halves u b h with splitℕ-≤ u b
  ... | inl le = le
  ... | inr lt = E.rec (<-irrefl (≤-trans (subst (_≤ u + u) (cong suc (+-suc b b)) (≤-+-≤ lt lt)) h))

  edge : ∀ a b u → u + u ≤ a → c a b u ≡ choose₂ (b ∸ suc u) (a ∸ (u + u))
  edge a b u le with ≤Dec (u + u) a
  ... | yes _ = refl
  ... | no n = E.rec (n le)

odd-edge : ∀ b u → c (suc (b + b)) (suc b) u ≡ false
odd-edge b u with splitℕ-≤ (u + u) (suc (b + b))
... | inr lt = off (suc (b + b)) (suc b) u lt
... | inl le with compare-halves u b le
... | v , e = subst (λ b → c (suc (b + b)) (suc b) u ≡ false) e
  (cong (λ a → c a (suc (v + u)) u) (sym (cong suc (collect u v)))
    ∙ at (suc (v + v)) u (suc (v + u)) ∙ cong (λ n → choose₂ n (suc (v + v))) (+∸ v u)
    ∙ above v (suc (v + v)) (suc-≤-suc ≤SumLeft))

even-edge-hit : ∀ b → c (b + b) b b ≡ true
even-edge-hit b = at 0 b b

even-edge-miss : ∀ b u → ¬ (b ≡ u) → c (b + b) b u ≡ false
even-edge-miss b u neq with splitℕ-≤ (u + u) (b + b)
... | inr lt = off (b + b) b u lt
... | inl le with compare-halves u b (≤-suc le)
... | zero , p = E.rec (neq (sym p))
... | suc v , p = subst (λ b → c (b + b) b u ≡ false) p
  (cong (λ a → c a (suc v + u) u) (sym (collect u (suc v)))
   ∙ at (suc v + suc v) u (suc v + u)
   ∙ cong (λ n → choose₂ n (suc v + suc v)) (+∸ v u)
   ∙ above v (suc v + suc v) (suc-≤-suc ≤SumLeft))

almost-edge-hit : ∀ b → c (b + b) (suc b) b ≡ true
almost-edge-hit b = at 0 b (suc b)

almost-edge-miss : ∀ b u → ¬ (b ≡ u) → c (b + b) (suc b) u ≡ false
almost-edge-miss b u neq with splitℕ-≤ (u + u) (b + b)
... | inr lt = off (b + b) (suc b) u lt
... | inl le with compare-halves u b (≤-suc le)
... | zero , p = E.rec (neq (sym p))
... | suc v , p = subst (λ b → c (b + b) (suc b) u ≡ false) p
  (cong (λ a → c a (suc (suc v + u)) u) (sym (collect u (suc v)))
   ∙ at (suc v + suc v) u (suc (suc v + u))
   ∙ cong (λ n → choose₂ n (suc v + suc v)) (+∸ (suc v) u)
   ∙ above (suc v) (suc v + suc v) (subst (suc (suc v) ≤_) (sym (cong suc (+-suc v v))) (suc-≤-suc (suc-≤-suc ≤SumLeft))))
