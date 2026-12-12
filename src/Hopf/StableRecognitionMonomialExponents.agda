{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionMonomialExponents where

-- The actual sorted Mon m d basis is equivalent to finite exponent
-- vectors on the generators of degree <= Q whenever d <= Q.  Its
-- evaluation is the product of the named generator powers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ; injSuc; znots; snotz)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Bijections.Product using (ℕ×ℕ≅ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.SumFin as Fin
import Cubical.Data.Empty as Empty
open import LW.CohBase using (cupH)
open import Hopf.StableRecognition using (K; generator; monClass; classOf)
import Hopf.StableRecognitionIndices as I
import Hopf.StableRecognitionFiniteGenerators as Finite
import Hopf.StableRecognitionFiniteExponents as Exponents
import Hopf.StableRecognitionCohomologyTotal as Total

opaque
  code-injective : (xs ys : List ℕ) → I.code xs ≡ I.code ys → xs ≡ ys
  code-injective [] [] same = refl
  code-injective [] (y ∷ ys) same = Empty.rec (znots same)
  code-injective (x ∷ xs) [] same = Empty.rec (snotz same)
  code-injective (x ∷ xs) (y ∷ ys) same = cong₂ _∷_ (cong fst paired)
    (code-injective xs ys (cong snd paired))
    where
    paired : (x , I.code xs) ≡ (y , I.code ys)
    paired = isoFunInjective ℕ×ℕ≅ℕ _ _ (injSuc same)

  generator-code-injective : ∀ {m} (x y : I.Gen m)
    → I.code (fst x) ≡ I.code (fst y) → x ≡ y
  generator-code-injective x y same =
    Σ≡Prop (λ w → isProp× (I.admissibleProp w) isProp≤)
      (code-injective (fst x) (fst y) same)

module At (m Q : ℕ) where
  module G = Finite.At m Q

  Index : Type
  Index = G.BoundedGenerators

  key : Index → ℕ
  key x = I.code (fst (fst x))

  key-injective : ∀ x y → key x ≡ key y → x ≡ y
  key-injective x y same = Σ≡Prop (λ _ → isProp≤)
    (generator-code-injective (fst x) (fst y) same)

  number : ℕ
  number = fst G.finite-generators

  enumeration : Index ≃ Fin.Fin number
  enumeration = snd G.finite-generators

  module E = Exponents.On Index key key-injective number enumeration
  module W = E.Weighted (λ x → I.gdegree (fst x))
  private module T = Total.On (K m)

  forget : List Index → List (I.Gen m)
  forget = map fst

  private
    forget-degree : ∀ xs → W.degree xs ≡ I.degree (forget xs)
    forget-degree [] = refl
    forget-degree (x ∷ []) = +-zero (I.gdegree (fst x))
    forget-degree (x ∷ y ∷ xs) = cong (I.gdegree (fst x) +_) (forget-degree (y ∷ xs))

    forget-sorted : ∀ xs → E.S.Sorted xs → I.Sorted (forget xs)
    forget-sorted [] sorted = tt
    forget-sorted (x ∷ []) sorted = tt
    forget-sorted (x ∷ y ∷ xs) sorted = fst (fst sorted) , forget-sorted (y ∷ xs) (snd sorted)

    before-chain : ∀ x y ys → key x ≤ key y → I.Sorted (forget (y ∷ ys)) → E.S.Before x (y ∷ ys)
    before-chain x y [] xy sorted = xy , tt
    before-chain x y (z ∷ zs) xy sorted = xy , before-chain x z zs (≤-trans xy (fst sorted)) (snd sorted)

    lift-sorted : ∀ xs → I.Sorted (forget xs) → E.S.Sorted xs
    lift-sorted [] sorted = tt
    lift-sorted (x ∷ []) sorted = tt , tt
    lift-sorted (x ∷ y ∷ xs) sorted =
      before-chain x y xs (fst sorted) (snd sorted) , lift-sorted (y ∷ xs) (snd sorted)

  Within : ℕ → List (I.Gen m) → Type
  Within D [] = Unit
  Within D (x ∷ xs) = (I.gdegree x ≤ D) × Within D xs

  private
    weaken : ∀ {D R} → D ≤ R → (xs : List (I.Gen m)) → Within D xs → Within R xs
    weaken bound [] all = tt
    weaken bound (x ∷ xs) all = ≤-trans (fst all) bound , weaken bound xs (snd all)

    all-degree : ∀ xs → Within (I.degree xs) xs
    all-degree [] = tt
    all-degree (x ∷ []) = ≤-refl , tt
    all-degree (x ∷ y ∷ xs) = ≤SumLeft , weaken ≤SumRight (y ∷ xs) (all-degree (y ∷ xs))

  all-bounded : ∀ {d} → d ≤ Q → (v : I.Mon m d) → Within Q (fst v)
  all-bounded range (xs , sorted , deg) = weaken
    (subst (_≤ Q) (sym deg) range) xs (all-degree xs)

  annotate : (xs : List (I.Gen m)) → Within Q xs → List Index
  annotate [] all = []
  annotate (x ∷ xs) all = (x , fst all) ∷ annotate xs (snd all)

  private
    forget-annotate : ∀ xs all → forget (annotate xs all) ≡ xs
    forget-annotate [] all = refl
    forget-annotate (x ∷ xs) all = cong (x ∷_) (forget-annotate xs (snd all))

    annotate-forget : ∀ xs all → annotate (forget xs) all ≡ xs
    annotate-forget [] all = refl
    annotate-forget (x ∷ xs) all = cong₂ _∷_
      (Σ≡Prop (λ _ → isProp≤) refl) (annotate-forget xs (snd all))

  original : ∀ {d} → W.HomogeneousMonomial d → I.Mon m d
  original ((xs , sorted) , deg) = forget xs , forget-sorted xs sorted , sym (forget-degree xs) ∙ deg

  bounded-monomial-iso : ∀ d → d ≤ Q → Iso (W.HomogeneousMonomial d) (I.Mon m d)
  Iso.fun (bounded-monomial-iso d range) = original
  Iso.inv (bounded-monomial-iso d range) v@((xs , sorted , deg)) =
    (annotate xs (all-bounded range v) ,
      lift-sorted _ (subst I.Sorted (sym (forget-annotate xs (all-bounded range v))) sorted)) ,
    forget-degree _ ∙ cong I.degree (forget-annotate xs (all-bounded range v)) ∙ deg
  Iso.sec (bounded-monomial-iso d range) v@(xs , sorted , deg) =
    Σ≡Prop (λ xs → isProp× (I.sortedProp xs) (isSetℕ _ _))
      (forget-annotate xs (all-bounded range v))
  Iso.ret (bounded-monomial-iso d range) ((xs , sorted) , deg) =
    Σ≡Prop (λ _ → isSetℕ _ _) (Σ≡Prop E.S.sorted-prop (annotate-forget xs _))

  monomial-exponent-iso : ∀ d → d ≤ Q → Iso (I.Mon m d) (W.HomogeneousExponents d)
  monomial-exponent-iso d range = compIso (invIso (bounded-monomial-iso d range)) (W.homogeneous-iso d)

  private
    module Product = E.S.Fold T.one T._⊗_ (λ a b c → sym (T.mul-assoc a b c)) T.mul-comm
      (λ x → T.embed (generator (fst x)))

    fold-class : ∀ xs → Product.fold xs ≡ T.embed (monClass (forget xs))
    fold-class [] = refl
    fold-class (x ∷ []) = T.mul-unit (T.embed (generator (fst x)))
    fold-class (x ∷ y ∷ xs) = cong (T.embed (generator (fst x)) T.⊗_) (fold-class (y ∷ xs))
      ∙ sym (T.embed-cast (+'≡+ (I.gdegree (fst x)) (I.degree (forget (y ∷ xs))))
        (cupH (I.gdegree (fst x)) (I.degree (forget (y ∷ xs)))
          (generator (fst x)) (monClass (forget (y ∷ xs)))))

    fold-append : ∀ xs ys → Product.fold (xs ++ ys) ≡ Product.fold xs T.⊗ Product.fold ys
    fold-append [] ys = sym (T.unit-mul (Product.fold ys))
    fold-append (x ∷ xs) ys = cong (T.embed (generator (fst x)) T.⊗_) (fold-append xs ys)
      ∙ T.mul-assoc (T.embed (generator (fst x))) (Product.fold xs) (Product.fold ys)

    fold-repeat : ∀ x k → Product.fold (E.repeat x k) ≡ T.power k (T.embed (generator (fst x)))
    fold-repeat x zero = refl
    fold-repeat x (suc k) = cong (T.embed (generator (fst x)) T.⊗_) (fold-repeat x k)

  finite-product : ∀ k → (Fin.Fin k → Index) → (Fin.Fin k → ℕ) → T.Total
  finite-product zero name exponent = T.one
  finite-product (suc k) name exponent = T.power (exponent (inl tt)) (T.embed (generator (fst (name (inl tt)))))
    T.⊗ finite-product k (λ i → name (inr i)) (λ i → exponent (inr i))

  private
    fold-expand : ∀ k name exponent → Product.fold (E.expand k name exponent) ≡ finite-product k name exponent
    fold-expand zero name exponent = refl
    fold-expand (suc k) name exponent = fold-append _ _
      ∙ cong₂ T._⊗_ (fold-repeat (name (inl tt)) (exponent (inl tt)))
        (fold-expand k (λ i → name (inr i)) (λ i → exponent (inr i)))

  exponent-value : E.Exponents → T.Total
  exponent-value f = finite-product number (invEq enumeration) (λ i → f (invEq enumeration i))

  opaque
    actual-product : ∀ {d} (f : W.HomogeneousExponents d)
      → T.embed (classOf (original (Iso.inv (W.homogeneous-iso d) f))) ≡ exponent-value (fst f)
    actual-product (f , deg) = T.embed-cast _ (monClass (forget (fst (E.normalize f))))
      ∙ sym (fold-class (fst (E.normalize f)))
      ∙ Product.fold-sort (E.expanded f)
      ∙ fold-expand number (invEq enumeration) (λ i → f (invEq enumeration i))
