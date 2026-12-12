{-# OPTIONS --safe #-}
module Hopf.MilnorActualRightAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; +-zero; +-assoc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_)
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation as A using (Raw; Op; Sq; _+A_; _*A_)
open import Hopf.RelationDual using (Dual)
open Dual
open import Hopf.StableRecognitionIndices using (Weight; rawWord; Adm; evalAdm)
open import Hopf.MilnorDyadicTrajectories using (equal; parityCoefficient)
open import Hopf.MilnorRightProfiles using (RightStep; profile; count; sumRight; right-cong; right-add; right-formula)
open import Hopf.MilnorDualCoordinates using (equal-on-admissibles)
import Hopf.StableRecognitionActualCoefficients as Actual

private
  T : Type
  T = Σ ℕ Op
  pack : ∀ {n} → Op n → T
  pack {n} a = n , a
  _◇_ : T → T → T
  (n , a) ◇ (m , b) = n + m , a *A b
  word : List ℕ → T
  word w = Weight w , Q.[ rawWord w ]
  raw : ∀ {n} → Raw n → T
  raw a = pack Q.[ a ]

  cast : ∀ {n m} (p : n ≡ m) (a : Raw n) → raw a ≡ raw (subst Raw p a)
  cast p a i = p i , Q.[ transport-filler (λ j → Raw (p j)) a i ]

  assoc : ∀ {h i j} (x : Raw h) (y : Raw i) (z : Raw j)
    → raw x ◇ (raw y ◇ raw z) ≡ (raw x ◇ raw y) ◇ raw z
  assoc {h} {i} {j} x y z = cast (+-assoc h i j) (A.mul x (A.mul y z))
    ∙ cong pack (Q.eq/ _ _ (A.mAssoc x y z))

  concatenate : ∀ w v → word (w ++ v) ≡ word w ◇ word v
  concatenate [] v = cong pack (sym (Q.eq/ _ _ (A.unitL (rawWord v))))
  concatenate (a ∷ w) v = cong (raw (A.sq a) ◇_) (concatenate w v)
    ∙ assoc (A.sq a) (rawWord w) (rawWord v)

  letter : ∀ r → word (r ∷ []) ≡ pack (Sq r)
  letter r = cast (+-zero r) (rawWord (r ∷ [])) ∙ cong pack (Q.eq/ _ _ (A.unitR (A.sq r)))

  right-word : ∀ n r (I : Adm n) → word (I .fst ++ r ∷ []) ≡ pack (evalAdm I *A Sq r)
  right-word n r (w , adm , degree) = concatenate w (r ∷ [])
    ∙ cong (word w ◇_) (letter r)
    ∙ cong (_◇ pack (Sq r)) (cast degree (rawWord w))

  read : List ℕ → T → Bool
  read cs (n , a) = Actual.coefficient n cs a

  distR : ∀ {n m} (a b : Op n) (c : Op m) → (a +A b) *A c ≡ a *A c +A b *A c
  distR = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c → Q.eq/ _ _ (A.distR a b c)
  distribute : ∀ a b c → a and (b ⊕ c) ≡ (a and b) ⊕ (a and c)
  distribute false b c = refl
  distribute true b c = refl

right : ∀ n r → List ℕ → Dual n
eval (right n r cs) a = Actual.coefficient (n + r) cs (a *A Sq r)
additivity (right n r cs) a b = cong (Actual.coefficient (n + r) cs) (distR a b (Sq r))
  ∙ Actual.coefficient-add (n + r) cs (a *A Sq r) (b *A Sq r)

substitution : ∀ n r → List ℕ → Dual n
eval (substitution n r cs) a = sumRight cs
  (λ s → equal r (count s) and Actual.coefficient n (profile s) a)
additivity (substitution n r cs) a b = right-cong cs _ _ (λ s →
    cong (equal r (count s) and_) (Actual.coefficient-add n (profile s) a b)
      ∙ distribute (equal r (count s)) (Actual.coefficient n (profile s) a) (Actual.coefficient n (profile s) b))
  ∙ right-add cs (λ s → equal r (count s) and Actual.coefficient n (profile s) a)
    (λ s → equal r (count s) and Actual.coefficient n (profile s) b)

opaque
  on-admissible : ∀ n r cs (I : Adm n) → eval (right n r cs) (evalAdm I) ≡ eval (substitution n r cs) (evalAdm I)
  on-admissible n r cs I = sym (cong (read cs) (right-word n r I))
    ∙ Actual.on-word (I .fst ++ r ∷ []) cs ∙ right-formula (I .fst) r cs
    ∙ sym (right-cong cs _ _ (λ s → cong (equal r (count s) and_) (Actual.on-admissible n (profile s) I)))

  -- This identity is on the actual quotient operations, not merely on
  -- raw words or a hypothetical polynomial coordinate model.
  actual-right : ∀ n r cs (a : Op n)
    → Actual.coefficient (n + r) cs (a *A Sq r)
      ≡ sumRight cs (λ s → equal r (count s) and Actual.coefficient n (profile s) a)
  actual-right n r cs = equal-on-admissibles (right n r cs) (substitution n r cs) (on-admissible n r cs)
