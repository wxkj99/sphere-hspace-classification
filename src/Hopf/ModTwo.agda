{-# OPTIONS --safe --lossy-unification #-}
module Hopf.ModTwo where

open import Cohomology hiding (zeroH; plus)
open import Cohomology public using (zeroH; plus)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.List.Base using (List; []; _∷_)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.StableAlgebra using (doubleH)

private variable X Y A : Type

zero-plus : ∀ {X} n → plus {X} n (zeroH n) (zeroH n) ≡ zeroH n
zero-plus n = E.lUnitₕ n {G = ℤ/2} (zeroH n)

All : (A → Type) → List A → Type
All P [] = Unit
All P (x ∷ xs) = P x × All P xs

decAll : ∀ {P : A → Type} → (∀ x → Dec (P x)) → ∀ xs → Dec (All P xs)
decAll d [] = yes tt
decAll d (x ∷ xs) = Dec× (d x) (decAll d xs)

each : ∀ {P Q : A → Type} (xs : List A) → All P xs → (∀ x → P x → Q x) → All Q xs
each [] h f = tt
each (x ∷ xs) h f = f x (h .fst) , each xs (h .snd) f

module Linear {X : Type} (n : ℕ) where
  V = H n X
  z = zeroH {X} n
  _⊞_ = plus {X} n
  unit = E.lUnitₕ n {G = ℤ/2} {A = X}
  runit = E.rUnitₕ n {G = ℤ/2} {A = X}
  assoc = E.assocₕ n {G = ℤ/2} {A = X}
  comm = E.commₕ n {G = ℤ/2} {A = X}
  double = doubleH {W = X} n

  exchange : ∀ x y w → x ⊞ (y ⊞ w) ≡ y ⊞ (x ⊞ w)
  exchange x y w = assoc x y w ∙ cong (_⊞ w) (comm x y) ∙ sym (assoc y x w)

  listSum : (A → V) → List A → V
  listSum f [] = z
  listSum f (x ∷ xs) = f x ⊞ listSum f xs

  vanish : (f : A → V) (xs : List A) → All (λ x → f x ≡ z) xs → listSum f xs ≡ z
  vanish f [] _ = refl
  vanish f (x ∷ xs) h = cong₂ _⊞_ (h .fst) (vanish f xs (h .snd)) ∙ unit z

  scale : Bool → V → V
  scale false x = z
  scale true x = x

  scale+ : ∀ b c x → scale (b ⊕ c) x ≡ scale b x ⊞ scale c x
  scale+ false c x = sym (unit _)
  scale+ true false x = sym (runit _)
  scale+ true true x = sym (double _)

  shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
  shuffle a b c d = sym (assoc a b _) ∙ cong (a ⊞_) (exchange b c d) ∙ assoc a c _

  sum : ℕ → (ℕ → V) → V
  sum zero f = f 0
  sum (suc k) f = sum k f ⊞ f (suc k)

  sum-path : ∀ k {f g} → (∀ i → i ≤ k → f i ≡ g i) → sum k f ≡ sum k g
  sum-path zero h = h 0 ≤-refl
  sum-path (suc k) h = cong₂ _⊞_ (sum-path k (λ i p → h i (≤-suc p))) (h (suc k) ≤-refl)

  sum-zero : ∀ k → sum k (λ _ → z) ≡ z
  sum-zero zero = refl
  sum-zero (suc k) = cong (_⊞ z) (sum-zero k) ∙ runit z

  expand : ℕ → (ℕ → V) → (ℕ → Bool) → V
  expand k f w = sum k (λ i → scale (w i) (f i))

  expand-xor : ∀ d f w v → expand d f (λ u → w u ⊕ v u) ≡ expand d f w ⊞ expand d f v
  expand-xor zero f w v = scale+ (w 0) (v 0) (f 0)
  expand-xor (suc d) f w v = cong₂ _⊞_ (expand-xor d f w v) (scale+ (w (suc d)) (v (suc d)) (f (suc d)))
    ∙ shuffle _ _ _ _

  expand-zero : ∀ d f → expand d f (λ _ → false) ≡ z
  expand-zero d _ = sum-zero d

distribute : ∀ {n m} (f : H n X → H m Y)
  → f (zeroH n) ≡ zeroH m
  → (∀ x y → f (plus n x y) ≡ plus m (f x) (f y))
  → (v : A → H n X) (w : A → H m Y) (xs : List A)
  → All (λ i → f (v i) ≡ w i) xs
  → f (Linear.listSum {X} n v xs) ≡ Linear.listSum {Y} m w xs
distribute f z add v w [] _ = z
distribute f z add v w (i ∷ xs) h = add _ _
  ∙ cong₂ (plus _) (h .fst) (distribute f z add v w xs (h .snd))
