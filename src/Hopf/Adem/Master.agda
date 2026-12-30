{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Adem.Master where

open import Basics
open import LW.CohBase using (H; T; pullH; componentH)
open import LW.StableAlgebra
open import LW.TaggedLaws using (T-iterate)
open import Hopf.Adem.Scalar using (Residue; residue; test; probe; offsets; strip)
open import Hopf.Adem.Relation
open import Hopf.Adem.Diagonal
open import Hopf.Adem.Extension
open import Hopf.Adem.Cartan
open import Hopf.Adem.Swap

-- At i + j = d the two orders of iteration give weights u^(2i) v^(d−i)
-- and v^(2i) u^(d−i) after removing (uv)^m. The same coefficient test
-- reads the Adem sum in the first order and the input pair in the second.
module Actual {X : Type} (m α β : ℕ) (x : H m X) where
  d = α + β
  D = d + m
  open Degree m d x hiding (V)
  open Sum {X} D
  open Iterated X D
  open Tests X D
  open Test
  f = test m α β
  g = residue α β
  module P = Pair X D f
  read : Residue → Index → Bool
  read h (p , e) = probe h p e
  Y = T (m +' m) (T m x)
  N = (m +' m) +' (m +' m)

  scale0 : ∀ b → scale b z ≡ z
  scale0 false = refl
  scale0 true = refl

  module Orientation (F : Test Z)
      (up : ∀ n i a → run F (suc n) i (raise n u a) ≡ run F n (U i) a)
      (vp : ∀ n i a → run F (suc n) i (raise n v a) ≡ run F n (V i) a)
      (o : Index → Index)
      (base : ∀ n i a → run F n i (pullH n P.π a) ≡ P.B.at n (o i) a)
      (shift : ∀ p q → read f (o (m + p , m + q)) ≡ read g (o (p , q))) where
    open Apply F up vp
    w : ℕ → Bool
    w i = read g (o (i + i , d ∸ i))
    term : ℕ → H D X
    term i = scale (w i) (q i)

    van : ∀ i → q i ≡ z → term i ≡ z
    van i e = cong (scale (w i)) e ∙ scale0 (w i)

    extract : ∀ i p → p + i ≡ m → ∀ j r → r + j ≡ i + m →
      second d p (j + (i + m)) r (pullH _ snd (componentH (i + m) _ (inner i))) ≡ marker i d (term i) j
    extract i p a j r b = cong (run F _ ix) (pull-compose _ snd drop y) ∙ base _ ix y ∙ select
      where
      n = j + (i + m)
      y = componentH (i + m) n (inner i)
      ix : Index
      ix = r + d , p + d
      select : P.B.at n (o ix) y ≡ marker i d (term i) j
      select with discreteℕ (j + i) d
      ... | no ne = P.B.miss n (λ h → ne (inj-+m {m = m} (sym (+-assoc j i m) ∙ h))) (o ix) y
      ... | yes e = cong (λ n → P.B.at n (o ix) (componentH (i + m) n (inner i))) (grade i j e)
        ∙ P.B.hit (o ix .fst) (o ix .snd) (q i)
        ∙ cong (λ v → scale v (q i))
            (cong (λ u → read f (o u)) (offsets m d i j p r a b e) ∙ shift (i + i) (d ∸ i))

    row : run F N (d , d) Y ≡ sum d term
    row = First.integrate m d x term column
      ∙ change m d term (λ i h → van i (unstable i h)) (λ i h → van i (too-late i h))
      where
      column : ∀ i p → p + i ≡ m → first d (i + m) p (pullH _ snd (inner i)) ≡ term i
      column i p e = cong (run F _ (d , p + d)) (natural (i + m) snd (inner i))
        ∙ Second.integrate (i + m) d p (inner i) (marker i d (term i)) (extract i p e)
        ∙ pick i d (term i) (i + m) (λ h → van i (absent i h))

  module L = Orientation P.left P.left-u P.left-v (λ t → t) P.left-base (strip m α β)
  module R = Orientation P.right P.right-u P.right-v P.swap P.right-base (λ p q → strip m α β q p)

  equalRows : Relation.Comparison m α β x
  equalRows = sym L.row ∙ cong (run P.left N (d , d)) (T-iterate m x) ∙ R.row
