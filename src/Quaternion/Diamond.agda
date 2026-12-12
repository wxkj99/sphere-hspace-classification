{-# OPTIONS --cubical --safe #-}
{-
  Diamonds in joins, following Buchholtz–Rijke §4 (Def. 4.3, 4.4 and the
  "twist cube" of Def. 4.8), the universal diamond family over Susp Bool,
  and its swap symmetry.
-}
module Quaternion.Diamond where

open import Cubical.Foundations.Prelude
open import Cubical.HITs.Join
open import Cubical.HITs.Susp
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Foundations.Function using (_∘_)

private variable
  ℓ ℓ' ℓ'' ℓ''' : Level

-- functions commute with hcomp, up to a path
hmap : {X : Type ℓ} {Y : Type ℓ'} (f : X → Y) {φ : I}
       (u : I → Partial φ X) (u0 : X [ φ ↦ u i0 ])
     → hcomp (λ k o → f (u k o)) (f (outS u0)) ≡ f (hcomp u (outS u0))
hmap f {φ} u u0 t =
  hcomp (λ k → λ { (φ = i1) → f (u k 1=1) ; (t = i1) → f (hfill u u0 k) }) (f (outS u0))

-- functorial action of join on maps (definitional on push)
jmap : {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''}
     → (A → A') → (C → C') → join A C → join A' C'
jmap f h (inl a) = inl (f a)
jmap f h (inr c) = inr (h c)
jmap f h (push a c i) = push (f a) (h c) i

-- join maps that exchange the two factors
jswap : {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''}
      → (A → C') → (C → A') → join A C → join A' C'
jswap F G (inl a) = inr (F a)
jswap F G (inr c) = inl (G c)
jswap F G (push a c i) = push (G c) (F a) (~ i)

module _ {A : Type ℓ} {C : Type ℓ'} where

  -- the diamond with A-corners a, a' and C-corners b, b'
  Diamond : (a a' : A) (b b' : C) → Type (ℓ-max ℓ ℓ')
  Diamond a a' b b' = Square (push a b) (sym (push a' b')) (push a b') (sym (push a' b))

  sysA : (a : A) (b b' : C) (i j : I) → I → Partial (~ i ∨ i ∨ ~ j ∨ j) (join A C)
  sysA a b b' i j k = λ { (i = i0) → push a b  (j ∧ k)
                        ; (i = i1) → push a b' (~ j ∧ k)
                        ; (j = i0) → push a b' (i ∧ k)
                        ; (j = i1) → push a b  (~ i ∧ k) }

  sysB : (a a' : A) (b : C) (i j : I) → I → Partial (~ i ∨ i ∨ ~ j ∨ j) (join A C)
  sysB a a' b i j k = λ { (i = i0) → push a  b (j ∨ ~ k)
                        ; (i = i1) → push a' b (~ j ∨ ~ k)
                        ; (j = i0) → push a  b (i ∨ ~ k)
                        ; (j = i1) → push a' b (~ i ∨ ~ k) }

  -- Def. 4.3: equal A-corners
  diamondA : (a : A) (b b' : C) → Diamond a a b b'
  diamondA a b b' i j = hcomp (sysA a b b' i j) (inl a)

  -- Def. 4.3: equal C-corners
  diamondB : (a a' : A) (b : C) → Diamond a a' b b
  diamondB a a' b i j = hcomp (sysB a a' b i j) (inr b)

  -- moving the corners along paths
  moveD : {a a₁ a' a₁' : A} {b b₁ b' b₁' : C}
        → a ≡ a₁ → a' ≡ a₁' → b ≡ b₁ → b' ≡ b₁'
        → Diamond a a' b b' → Diamond a₁ a₁' b₁ b₁'
  moveD α α' β β' D = transport (λ t → Diamond (α t) (α' t) (β t) (β' t)) D

-- Def. 4.4: diamonds are mapped by join maps (definitionally)
mapD : {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''}
     → (f : A → A') (h : C → C') {a a' : A} {b b' : C}
     → Diamond a a' b b' → Diamond (f a) (f a') (h b) (h b')
mapD f h D i j = jmap f h (D i j)

-- swap the factors and reflect the second coordinate
swapRefl : {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''}
         → (F : A → C') (G : C → A') {a a' : A} {b b' : C}
         → Diamond a a' b b' → Diamond (G b) (G b') (F a) (F a')
swapRefl F G D i j = jswap F G (D i (~ j))

module _ {A : Type ℓ} {C : Type ℓ'} {A' : Type ℓ''} {C' : Type ℓ'''} where

  mapD-A : (f : A → A') (h : C → C') (a : A) (b b' : C)
         → mapD f h (diamondA a b b') ≡ diamondA (f a) (h b) (h b')
  mapD-A f h a b b' t i j = hmap (jmap f h) (sysA a b b' i j) (inS (inl a)) (~ t)

  mapD-B : (f : A → A') (h : C → C') (a a' : A) (b : C)
         → mapD f h (diamondB a a' b) ≡ diamondB (f a) (f a') (h b)
  mapD-B f h a a' b t i j = hmap (jmap f h) (sysB a a' b i j) (inS (inr b)) (~ t)

  swapRefl-B : (F : A → C') (G : C → A') (a a' : A) (b : C)
             → swapRefl F G (diamondB a a' b) ≡ diamondA (G b) (F a) (F a')
  swapRefl-B F G a a' b t i j = hmap (jswap F G) (sysB a a' b i (~ j)) (inS (inr b)) (~ t)

  swapRefl-A : (F : A → C') (G : C → A') (a : A) (b b' : C)
             → swapRefl F G (diamondA a b b') ≡ diamondB (G b) (G b') (F a)
  swapRefl-A F G a b b' t i j = hmap (jswap F G) (sysA a b b' i (~ j)) (inS (inl a)) (~ t)

------------------------------------------------------------------------
-- degenerate diamonds and the twist cube

module _ {Y : Type ℓ} where

  sysF : {u v : Y} (e : u ≡ v) (t i j : I) → I → Partial (~ i ∨ i ∨ ~ j ∨ j) Y
  sysF e t i j k = λ { (i = i0) → e ((j ∧ (k ∨ ~ t)) ∨ (~ t ∧ ~ k))
                     ; (i = i1) → e ((~ j ∧ (k ∨ ~ t)) ∨ (~ t ∧ ~ k))
                     ; (j = i0) → e ((i ∧ (k ∨ ~ t)) ∨ (~ t ∧ ~ k))
                     ; (j = i1) → e ((~ i ∧ (k ∨ ~ t)) ∨ (~ t ∧ ~ k)) }

  -- an explicit path between the two degenerate fillers
  Fill : {u v : Y} (e : u ≡ v) (t : I) → Square e (sym e) e (sym e)
  Fill e t i j = hcomp (sysF e t i j) (e (~ t))

module _ {X : Type ℓ} where

  Fill-B : (n : X) → Fill (push n n) i0 ≡ diamondB n n n
  Fill-B n = refl

  Fill-A : (n : X) → Fill (push n n) i1 ≡ diamondA n n n
  Fill-A n = refl

  TwistP : (s n : X) (p : n ≡ s) → Type ℓ
  TwistP s n p = PathP (λ i → Diamond s (p i) n (p i)) (diamondB s n n) (diamondA s n s)

  -- the "twist cube" of Buchholtz–Rijke, in a symmetric join X * X
  twist : (s n : X) (p : n ≡ s) → TwistP s n p
  twist s n = J (λ s p → TwistP s n p) (λ t → Fill (push n n) t)

  twist-refl : (n : X) → twist n n refl ≡ (λ t → Fill (push n n) t)
  twist-refl n = JRefl (λ s p → TwistP s n p) (λ t → Fill (push n n) t)

-- the universal diamond family  D(−1, x; 1, x)  over x : Susp Bool
U : (x : Susp Bool) → Diamond {A = Susp Bool} {C = Susp Bool} south x north x
U north = diamondB south north north
U south = diamondA south north south
U (merid t i) = twist south north (merid t) i
