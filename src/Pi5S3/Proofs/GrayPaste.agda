{-

General pushout lemmas used for Gray's theorem.

1. Pasting:  Pushout p (inl ∘ q) ≃ Pushout (inr ∘ j) (λ _ → tt)
   for L ←p M →q N and j : K → N (inl : N → Pushout j (λ _ → tt),
   inr : N → Pushout p q).

2. Collapsing a fold: for pointed f : X →∙ Y, let V be the wedge of
   (Y , f x₀) and (X , x₀), and fv : X ∨ X → V the map f ∨ id. Then
   Pushout (λ w → tt , fold w) fv ≃ Y.

-}
module Pi5S3.Proofs.GrayPaste where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge

private
  variable
    ℓ ℓ' ℓ'' ℓ''' ℓ'''' : Level

------------------------------------------------------------------------
-- 1. Pasting

module _ {L : Type ℓ} {M : Type ℓ'} {N : Type ℓ''} {K : Type ℓ'''}
         (p : M → L) (q : M → N) (j : K → N) where

  private
    Nj : Type _
    Nj = Pushout j (λ _ → tt)

    Ppq : Type _
    Ppq = Pushout p q

    inlNj : N → Nj
    inlNj = inl

    inrP : N → Ppq
    inrP = inr

    LHS RHS : Type _
    LHS = Pushout p (λ m → inlNj (q m))
    RHS = Pushout (λ k → inrP (j k)) (λ (_ : K) → tt)

    fwd : LHS → RHS
    fwd (inl l) = inl (inl l)
    fwd (inr (inl n)) = inl (inr n)
    fwd (inr (inr tt)) = inr tt
    fwd (inr (push k i)) = push k i
    fwd (push m i) = inl (push m i)

    bwd : RHS → LHS
    bwd (inl (inl l)) = inl l
    bwd (inl (inr n)) = inr (inl n)
    bwd (inl (push m i)) = push m i
    bwd (inr tt) = inr (inr tt)
    bwd (push k i) = inr (push k i)

    fb : (x : RHS) → fwd (bwd x) ≡ x
    fb (inl (inl l)) = refl
    fb (inl (inr n)) = refl
    fb (inl (push m i)) = refl
    fb (inr tt) = refl
    fb (push k i) = refl

    bf : (x : LHS) → bwd (fwd x) ≡ x
    bf (inl l) = refl
    bf (inr (inl n)) = refl
    bf (inr (inr tt)) = refl
    bf (inr (push k i)) = refl
    bf (push m i) = refl

  pasteIso : Iso LHS RHS
  pasteIso = iso fwd bwd fb bf

------------------------------------------------------------------------
-- 2. Collapsing a fold

-- a cube-filling lemma (proved by J)
private
  module _ {P : Type ℓ} {u v : P} where
    lcG : (a : u ≡ v) → Σ[ lc ∈ sym a ∙ a ≡ refl ]
      PathP (λ r → PathP (λ i → v ≡ a i) (sym a) (lc r))
            (λ i j → compPath-filler (sym a) a i j)
            (λ i j → a (i ∨ ~ j))
    lcG = J (λ v a → Σ[ lc ∈ sym a ∙ a ≡ refl ]
               PathP (λ r → PathP (λ i → v ≡ a i) (sym a) (lc r))
                     (λ i j → compPath-filler (sym a) a i j)
                     (λ i j → a (i ∨ ~ j)))
            ((λ r j → compPath-filler (λ _ → u) (λ _ → u) (~ r) j)
            , λ r i j → compPath-filler (λ _ → u) (λ _ → u) (i ∧ ~ r) j)

module Collapse {X∙ : Pointed ℓ} {Y : Type ℓ'} (f : typ X∙ → Y) where
  private
    X = typ X∙
    x₀ = pt X∙

  V : Type _
  V = Pushout {A = Unit} (λ _ → f x₀) (λ _ → x₀)

  fv : X∙ ⋁ X∙ → V
  fv (inl x) = inl (f x)
  fv (inr x) = inr x
  fv (push tt i) = push tt i

  p₁ : X∙ ⋁ X∙ → Unit × X
  p₁ w = tt , fold⋁ w

  P₀ : Type _
  P₀ = Pushout p₁ fv

  Q : P₀ → Y
  Q (inl (tt , x)) = f x
  Q (inr (inl y)) = y
  Q (inr (inr x)) = f x
  Q (inr (push tt i)) = f x₀
  Q (push (inl x) i) = f x
  Q (push (inr x) i) = f x
  Q (push (push tt j) i) = f x₀

  ι : Y → P₀
  ι y = inr (inl y)

  private
    a : inl (tt , x₀) ≡ ι (f x₀)
    a = push (inl x₀)

    b : Path P₀ (inl (tt , x₀)) (inr (inr x₀))
    b = push (inr x₀)

    s : (k i : I) → P₀
    s k i = push (push tt k) i

    lc = lcG a .fst
    G = lcG a .snd

    sqSys : (k j r : I) → Partial (~ k ∨ k ∨ ~ j ∨ j) P₀
    sqSys k j r (k = i0) = lc r j
    sqSys k j r (k = i1) = (sym a ∙ b) j
    sqSys k j r (j = i0) = ι (f x₀)
    sqSys k j r (j = i1) = inr (push tt k)

    Sq : (k j : I) → P₀
    Sq k j = hcomp (sqSys k j) ((sym a ∙ (λ i → s k i)) j)

  ret : (x : P₀) → ι (Q x) ≡ x
  ret (inl (tt , x)) = sym (push (inl x))
  ret (inr (inl y)) = refl
  ret (inr (inr x)) = sym (push (inl x)) ∙ push (inr x)
  ret (inr (push tt k)) j = Sq k j
  ret (push (inl x) i) j = push (inl x) (i ∨ ~ j)
  ret (push (inr x) i) j = compPath-filler (sym (push (inl x))) (push (inr x)) i j
  ret (push (push tt k) i) j =
    hcomp (λ r → λ { (k = i0) → G r i j
                   ; (k = i1) → compPath-filler (sym a) b i j
                   ; (i = i0) → sym a j
                   ; (i = i1) → hfill (sqSys k j) (inS ((sym a ∙ (λ i → s k i)) j)) r
                   ; (j = i0) → ι (f x₀)
                   ; (j = i1) → s k i })
          (compPath-filler (sym a) (λ i → s k i) i j)

  P₀≃Y : Iso P₀ Y
  P₀≃Y = iso Q ι (λ _ → refl) ret
