{-# OPTIONS --safe #-}
module Hopf.MilnorTriangularLists where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; isSetBool; true≢false; ⊕-assoc; ⊕-comm)
open import Cubical.Relation.Nullary using (Discrete)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under; relabel)
import Hopf.StableRecognitionParity as P

sum : ∀ {X : Type} → (X → Bool) → List X → Bool
sum f [] = false
sum f (x ∷ xs) = f x ⊕ sum f xs

private
  switch : ∀ a b c → a ⊕ (b ⊕ c) ≡ b ⊕ (a ⊕ c)
  switch a b c = ⊕-assoc a b c ∙ cong (_⊕ c) (⊕-comm a b) ∙ sym (⊕-assoc b a c)
  cancel : ∀ a b → a ⊕ (a ⊕ b) ≡ b
  cancel false b = refl
  cancel true false = refl
  cancel true true = refl
  double : ∀ a → a ⊕ a ≡ false
  double false = refl
  double true = refl
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = sym (⊕-assoc a b (c ⊕ d))
    ∙ cong (a ⊕_) (switch b c d) ∙ ⊕-assoc a c (b ⊕ d)

sum-move : ∀ {X : Type} (f : X → Bool) {xs ys} → Move xs ys → sum f xs ≡ sum f ys
sum-move f (swap x y xs) = switch (f x) (f y) (sum f xs)
sum-move f (twice x xs) = cancel (f x) (sum f xs)
sum-move f (under x p) = cong (f x ⊕_) (sum-move f p)

fold : ∀ {X : Type} → (X → Bool) → F₂ X → Bool
fold f = Q.rec isSetBool (sum f) (λ _ _ → sum-move f)

sum-append : ∀ {X : Type} (f : X → Bool) xs ys → sum f (xs ++ ys) ≡ sum f xs ⊕ sum f ys
sum-append f [] ys = refl
sum-append f (x ∷ xs) ys = cong (f x ⊕_) (sum-append f xs ys)
  ∙ ⊕-assoc (f x) (sum f xs) (sum f ys)

fold-add : ∀ {X : Type} (f : X → Bool) (v w : F₂ X)
  → fold f (P.Free._⊕F_ X v w) ≡ fold f v ⊕ fold f w
fold-add {X} f = Q.elimProp2 (λ _ _ → isSetBool _ _) λ xs ys →
  cong (fold f) (P.Free.add-on X xs ys) ∙ sum-append f xs ys

sum-pointwise-add : ∀ {X : Type} (f g : X → Bool) xs
  → sum (λ x → f x ⊕ g x) xs ≡ sum f xs ⊕ sum g xs
sum-pointwise-add f g [] = refl
sum-pointwise-add f g (x ∷ xs) = cong ((f x ⊕ g x) ⊕_) (sum-pointwise-add f g xs)
  ∙ shuffle (f x) (g x) (sum f xs) (sum g xs)

fold-pointwise-add : ∀ {X : Type} (f g : X → Bool) v
  → fold (λ x → f x ⊕ g x) v ≡ fold f v ⊕ fold g v
fold-pointwise-add f g = Q.elimProp (λ _ → isSetBool _ _) (sum-pointwise-add f g)

sum-map : ∀ {X Y : Type} (f : Y → Bool) (h : X → Y) xs → sum f (map h xs) ≡ sum (λ x → f (h x)) xs
sum-map f h [] = refl
sum-map f h (x ∷ xs) = cong (f (h x) ⊕_) (sum-map f h xs)

fold-relabel : ∀ {X Y : Type} (f : Y → Bool) (h : X → Y) v → fold f (relabel h v) ≡ fold (λ x → f (h x)) v
fold-relabel f h = Q.elimProp (λ _ → isSetBool _ _) (sum-map f h)

-- Only a finite support is used here. The index set itself need not be
-- finite, and no inverse matrix or selected normal form is assumed.
module Ordered (X : Type) (discrete : Discrete X)
  (Before : X → X → Type)
  (transitive : ∀ {x y z} → Before x y → Before y z → Before x z)
  (compare : ∀ x y → (x ≡ y) ⊎ (Before x y ⊎ Before y x)) where

  module F = P.Free X
  module N = F.Normalize discrete

  Occurs : X → List X → Type
  Occurs x [] = E.⊥
  Occurs x (y ∷ ys) = (x ≡ y) ⊎ Occurs x ys

  Upper : List X → X → Type
  Upper xs p = ∀ x → Occurs x xs → (x ≡ p) ⊎ Before x p

  Peak : List X → Type
  Peak xs = Σ[ p ∈ X ] (Occurs p xs × Upper xs p)

  peak : ∀ x xs → Peak (x ∷ xs)
  peak x [] = x , inl refl , λ { y (inl p) → inl p ; y (inr ()) }
  peak x (y ∷ ys) with peak y ys
  ... | p , occurs , upper with compare x p
  ... | inl same = p , inr occurs , λ { z (inl zx) → inl (zx ∙ same) ; z (inr oz) → upper z oz }
  ... | inr (inl xp) = p , inr occurs , λ
    { z (inl zx) → inr (subst (λ z → Before z p) (sym zx) xp)
    ; z (inr oz) → upper z oz }
  ... | inr (inr px) = x , inl refl , bound
    where
    bound : Upper (x ∷ y ∷ ys) x
    bound z (inl zx) = inl zx
    bound z (inr oz) with upper z oz
    ... | inl zp = inr (subst (λ z → Before z x) (sym zp) px)
    ... | inr zp = inr (transitive zp px)

  fresh-absent : ∀ x xs → N.Fresh x xs → Occurs x xs → E.⊥
  fresh-absent x (y ∷ ys) fresh (inl same) = fresh .fst same
  fresh-absent x (y ∷ ys) fresh (inr occurs) = fresh-absent x ys (fresh .snd) occurs

  module Matrix (entry : X → X → Bool)
    (diagonal : ∀ x → entry x x ≡ true)
    (triangular : ∀ x y → Before x y → entry x y ≡ false) where

    private
      zero-rest : ∀ p xs → N.Fresh p xs → Upper xs p → sum (λ x → entry x p) xs ≡ false
      zero-rest p [] fresh upper = refl
      zero-rest p (x ∷ xs) fresh upper = cong₂ _⊕_ cell
        (zero-rest p xs (fresh .snd) (λ y oy → upper y (inr oy)))
        where
        cell : entry x p ≡ false
        cell with upper x (inl refl)
        ... | inl xp = E.rec (fresh .fst (sym xp))
        ... | inr xp = triangular x p xp

      single : ∀ p xs → N.NoDup xs → Occurs p xs → Upper xs p → sum (λ x → entry x p) xs ≡ true
      single p (x ∷ xs) (fresh , nd) (inl px) upper = cong₂ _⊕_
        (cong (entry x) px ∙ diagonal x)
        (zero-rest p xs (subst (λ z → N.Fresh z xs) (sym px) fresh) (λ y oy → upper y (inr oy)))
      single p (x ∷ xs) (fresh , nd) (inr occurs) upper = cong₂ _⊕_ cell
        (single p xs nd occurs (λ y oy → upper y (inr oy)))
        where
        cell : entry x p ≡ false
        cell with upper x (inl refl)
        ... | inl xp = E.rec (fresh-absent x xs fresh (subst (λ z → Occurs z xs) (sym xp) occurs))
        ... | inr xp = triangular x p xp

    detect-list : ∀ x xs → N.NoDup (x ∷ xs) → Σ[ p ∈ X ] (sum (λ y → entry y p) (x ∷ xs) ≡ true)
    detect-list x xs nd with peak x xs
    ... | p , occurs , upper = p , single p (x ∷ xs) nd occurs upper

    coefficient : F₂ X → X → Bool
    coefficient v p = fold (λ x → entry x p) v

    opaque
      zero-kernel : ∀ v → (∀ p → coefficient v p ≡ false) → v ≡ F.zeroF
      zero-kernel = Q.elimProp (λ _ → isPropΠ (λ _ → Q.squash/ _ _)) onList
        where
        onList : ∀ xs → (∀ p → coefficient Q.[ xs ] p ≡ false) → Q.[ xs ] ≡ F.zeroF
        onList xs zero = finish (N.normal xs) (N.normal-nodup xs) (N.normal-equal xs)
          where
          finish : ∀ (ys : List X) → N.NoDup ys → Path (F₂ X) Q.[ ys ] Q.[ xs ] → Q.[ xs ] ≡ F.zeroF
          finish [] nd same = sym same
          finish (y ∷ ys) nd same with detect-list y ys nd
          ... | p , on = E.rec (true≢false (sym on ∙ cong (λ v → coefficient v p) same ∙ zero p))

      separates : ∀ v w → (∀ p → coefficient v p ≡ coefficient w p) → v ≡ w
      separates v w same = F.sum-zero v w (zero-kernel (v F.⊕F w) λ p →
        fold-add (λ x → entry x p) v w ∙ cong (_⊕ coefficient w p) (same p) ∙ double (coefficient w p))
