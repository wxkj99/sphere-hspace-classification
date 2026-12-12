{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteGenerators where

-- Explicit finite orders on the bounded admissible-word and dyadic
-- generator sets.  No finiteness statement about unknown cohomology is
-- used: words are encoded by bounded lists of bounded natural numbers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Order.Inductive using (<→<ᵗ)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.List.Properties using (cons-inj₁; cons-inj₂; ¬nil≡cons; ¬cons≡nil)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
import Cubical.Data.Empty as Empty
import Cubical.Data.Fin as Fin
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
open import Cubical.Data.FinSet.Base using (isFinOrd; isFinOrd→isFinSet; isFinSet)
open import Cubical.Data.FinSet.Properties using (isFinOrdUnit; EquivPresIsFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ; isFinOrd×; isFinOrd⊎)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
open import Hopf.StableRecognitionIndices using (Gen; gdegree; Weight; Admissible; admissibleProp; head-positive; excess)
import Hopf.StableRecognitionTransgressionGenerators as Generators

private
  pair-dec : ∀ {A B : Type} → Dec A → Dec B → Dec (A × B)
  pair-dec (yes a) (yes b) = yes (a , b)
  pair-dec (no a) _ = no (λ p → a (fst p))
  pair-dec _ (no b) = no (λ p → b (snd p))

admissible-dec : (w : List ℕ) → Dec (Admissible w)
admissible-dec [] = yes tt
admissible-dec (a ∷ []) = <Dec 0 a
admissible-dec (a ∷ b ∷ w) = pair-dec (≤Dec (b + b) a) (admissible-dec (b ∷ w))

private
  tail-admissible : ∀ a w → Admissible (a ∷ w) → Admissible w
  tail-admissible a [] ad = tt
  tail-admissible a (b ∷ w) ad = snd ad

length≤weight : (w : List ℕ) → Admissible w → length w ≤ Weight w
length≤weight [] ad = ≤-refl
length≤weight (a ∷ w) ad = ≤-+-≤ (head-positive a w ad)
  (length≤weight w (tail-admissible a w ad))

module BoundedLists (D : ℕ) where
  -- Canonical codes for all lists of length <= k with entries <= D.
  Code : ℕ → Type
  Code zero = Unit
  Code (suc k) = Unit ⊎ (Fin.Fin (suc D) × Code k)

  finite-code : (k : ℕ) → isFinOrd (Code k)
  finite-code zero = isFinOrdUnit
  finite-code (suc k) = isFinOrd⊎ Unit isFinOrdUnit _
    (isFinOrd× (Fin.Fin (suc D)) (suc D , invEquiv (SumFin≃Fin (suc D)))
      (Code k) (finite-code k))

  decode : (k : ℕ) → Code k → List ℕ
  decode zero _ = []
  decode (suc k) (inl _) = []
  decode (suc k) (inr (a , c)) = fst a ∷ decode k c

  Each : List ℕ → Type
  Each [] = Unit
  Each (a ∷ w) = (a ≤ D) × Each w

  each-weight : (w : List ℕ) → Weight w ≤ D → Each w
  each-weight [] bound = tt
  each-weight (a ∷ w) bound = ≤-trans ≤SumLeft bound ,
    each-weight w (≤-trans ≤SumRight bound)

  encode : (k : ℕ) (w : List ℕ) → length w ≤ k → Each w → Code k
  encode zero [] short bounded = tt
  encode zero (a ∷ w) short bounded = Empty.rec (¬-<-zero short)
  encode (suc k) [] short bounded = inl tt
  encode (suc k) (a ∷ w) short bounded =
    inr ((a , <→<ᵗ (suc-≤-suc (fst bounded))) ,
      encode k w (pred-≤-pred short) (snd bounded))

  decode-encode : (k : ℕ) (w : List ℕ) (short : length w ≤ k) (bound : Each w)
    → decode k (encode k w short bound) ≡ w
  decode-encode zero [] short bound = refl
  decode-encode zero (a ∷ w) short bound = Empty.rec (¬-<-zero short)
  decode-encode (suc k) [] short bound = refl
  decode-encode (suc k) (a ∷ w) short bound =
    cong (a ∷_) (decode-encode k w (pred-≤-pred short) (snd bound))

  decode-injective : (k : ℕ) (c e : Code k) → decode k c ≡ decode k e → c ≡ e
  decode-injective zero c e same = isPropUnit c e
  decode-injective (suc k) (inl c) (inl e) same = cong inl (isPropUnit c e)
  decode-injective (suc k) (inl c) (inr e) same = Empty.rec (¬nil≡cons same)
  decode-injective (suc k) (inr c) (inl e) same = Empty.rec (¬cons≡nil same)
  decode-injective (suc k) (inr (a , c)) (inr (b , e)) same = cong inr
    (cong₂ _,_ (Fin.toℕ-injective (cons-inj₁ same)) (decode-injective k c e (cons-inj₂ same)))

module At (m D : ℕ) where
  private module Lists = BoundedLists D

  Predicate : List ℕ → Type
  Predicate w = Admissible w × ((excess w < m) × (m + Weight w ≤ D))

  predicate-prop : ∀ w → isProp (Predicate w)
  predicate-prop w = isProp× (admissibleProp w) (isProp× isProp≤ isProp≤)

  predicate-dec : ∀ w → Dec (Predicate w)
  predicate-dec w = pair-dec (admissible-dec w) (pair-dec (<Dec (excess w) m) (≤Dec (m + Weight w) D))

  Encoded : Type
  Encoded = Σ[ c ∈ Lists.Code D ] Predicate (Lists.decode D c)

  BoundedWords : Type
  BoundedWords = Σ[ w ∈ List ℕ ] Predicate w

  BoundedGenerators : Type
  BoundedGenerators = Σ[ x ∈ Gen m ] (gdegree x ≤ D)

  private
    word-bound : (w : List ℕ) → Predicate w → Weight w ≤ D
    word-bound w h = ≤-trans ≤SumRight (snd (snd h))

    short : (w : List ℕ) → Predicate w → length w ≤ D
    short w h = ≤-trans (length≤weight w (fst h)) (word-bound w h)

    encode-word : BoundedWords → Lists.Code D
    encode-word (w , h) = Lists.encode D w (short w h) (Lists.each-weight w (word-bound w h))

    decode-word : (v : BoundedWords) → Lists.decode D (encode-word v) ≡ fst v
    decode-word (w , h) = Lists.decode-encode D w (short w h) (Lists.each-weight w (word-bound w h))

  code-iso : Iso Encoded BoundedWords
  Iso.fun code-iso (c , h) = Lists.decode D c , h
  Iso.inv code-iso v = encode-word v , subst Predicate (sym (decode-word v)) (snd v)
  Iso.sec code-iso v = Σ≡Prop predicate-prop (decode-word v)
  Iso.ret code-iso (c , h) = Σ≡Prop (λ c → predicate-prop (Lists.decode D c))
    (Lists.decode-injective D (encode-word (Lists.decode D c , h)) c
      (decode-word (Lists.decode D c , h)))

  words-iso : Iso BoundedWords BoundedGenerators
  Iso.fun words-iso (w , ad , ex , bound) = (w , ad , ex) , bound
  Iso.inv words-iso ((w , ad , ex) , bound) = w , ad , ex , bound
  Iso.sec words-iso _ = refl
  Iso.ret words-iso _ = refl

  finite-encoded : isFinOrd Encoded
  finite-encoded = isFinOrdΣ (Lists.Code D) (Lists.finite-code D)
    (λ c → Predicate (Lists.decode D c))
    (λ c → DecProp→isFinOrd
      ((Predicate (Lists.decode D c) , predicate-prop (Lists.decode D c)) ,
        predicate-dec (Lists.decode D c)))

  finite-generators : isFinOrd BoundedGenerators
  finite-generators = EquivPresIsFinOrd
    (isoToEquiv (compIso code-iso words-iso)) finite-encoded

module Successor (n : ℕ) (positive : 0 < n) where
  private module G = Generators.Successor n positive

  finite-dyadic-indices : (D : ℕ) → isFinOrd (G.BoundedIndex D)
  finite-dyadic-indices D = EquivPresIsFinOrd
    (isoToEquiv (invIso (G.bounded-index-iso D))) (At.finite-generators (suc n) D)

  finite-dyadic-set : (D : ℕ) → isFinSet (G.BoundedIndex D)
  finite-dyadic-set D = isFinOrd→isFinSet (finite-dyadic-indices D)
