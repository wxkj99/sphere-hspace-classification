{-# OPTIONS --safe #-}
module Hopf.MilnorFiniteAdmissibles where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.List.Properties using (discreteList)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Properties using (isFinOrdUnit)
open import Cubical.Data.FinSet.Constructors using (isFinOrd⊎; isFinOrd×; isFinOrdΣ)
open import Cubical.Data.SumFin using (FinData≃SumFin)
import Cubical.Data.FinData as F
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
open import Cubical.Relation.Nullary.DecidablePropositions using (DecProp→isFinOrd)
import Cubical.Data.Empty as E
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionIndices using (Weight; Admissible; admissibleProp; head-positive; Adm)
open import Hopf.FiniteClosureImage using (finiteDiscreteSurjection)

admissibleDec : ∀ w → Dec (Admissible w)
admissibleDec [] = yes tt
admissibleDec (a ∷ []) = ≤Dec 1 a
admissibleDec (a ∷ b ∷ w) with ≤Dec (b + b) a | admissibleDec (b ∷ w)
... | yes p | yes q = yes (p , q)
... | no absent | _ = no (λ h → absent (h .fst))
... | _ | no absent = no (λ h → absent (h .snd))

admProp : ∀ n w → isProp (Admissible w × (Weight w ≡ n))
admProp n w = isProp× (admissibleProp w) (isSetℕ _ _)

discreteAdm : ∀ n → Discrete (Adm n)
discreteAdm n (v , av) (w , aw) with discreteList discreteℕ v w
... | yes p = yes (Σ≡Prop (admProp n) p)
... | no apart = no (λ p → apart (cong fst p))

tail-admissible : ∀ a w → Admissible (a ∷ w) → Admissible w
tail-admissible a [] p = tt
tail-admissible a (b ∷ w) p = p .snd

length-weight : ∀ w → Admissible w → length w ≤ Weight w
length-weight [] ok = ≤-refl
length-weight (a ∷ w) ok = ≤-+-≤ (head-positive a w ok)
  (length-weight w (tail-admissible a w ok))

-- A finite tree of all words of at most h letters, each at most b.
-- Its size is irrelevant; it is used only to give a concrete finite
-- enumeration of the admissible degree-n indices.
Words : ℕ → ℕ → Type
Words b zero = Unit
Words b (suc h) = Unit ⊎ (F.Fin (suc b) × Words b h)

words-finite : ∀ b h → isFinOrd (Words b h)
words-finite b zero = isFinOrdUnit
words-finite b (suc h) = isFinOrd⊎ Unit isFinOrdUnit _
  (isFinOrd× (F.Fin (suc b)) (suc b , FinData≃SumFin) (Words b h) (words-finite b h))

decode : ∀ {b} h → Words b h → List ℕ
decode zero w = []
decode (suc h) (inl _) = []
decode (suc h) (inr (a , w)) = F.toℕ a ∷ decode h w

Fits : ℕ → List ℕ → Type
Fits b [] = Unit
Fits b (a ∷ w) = (a ≤ b) × Fits b w

fits-weight : ∀ b w → Weight w ≤ b → Fits b w
fits-weight b [] small = tt
fits-weight b (a ∷ w) small = ≤-trans ≤SumLeft small ,
  fits-weight b w (≤-trans ≤SumRight small)

encode : ∀ b h w → length w ≤ h → Fits b w → Words b h
encode b zero [] len fits = tt
encode b zero (a ∷ w) len fits = E.rec (¬-<-zero len)
encode b (suc h) [] len fits = inl tt
encode b (suc h) (a ∷ w) len (small , fits) = inr
  (F.fromℕ' (suc b) a (suc-≤-suc small) , encode b h w (pred-≤-pred len) fits)

decode-encode : ∀ b h w len fits → decode h (encode b h w len fits) ≡ w
decode-encode b zero [] len fits = refl
decode-encode b zero (a ∷ w) len fits = E.rec (¬-<-zero len)
decode-encode b (suc h) [] len fits = refl
decode-encode b (suc h) (a ∷ w) len (small , fits) = cong₂ _∷_
  (F.toFromId' (suc b) a (suc-≤-suc small))
  (decode-encode b h w (pred-≤-pred len) fits)

private
  Legal : ∀ n → Words n n → Type
  Legal n w = Admissible (decode n w) × (Weight (decode n w) ≡ n)

  legalDec : ∀ n w → Dec (Legal n w)
  legalDec n w with admissibleDec (decode n w) | discreteℕ (Weight (decode n w)) n
  ... | yes a | yes p = yes (a , p)
  ... | no absent | _ = no (λ h → absent (h .fst))
  ... | _ | no absent = no (λ h → absent (h .snd))

  Catalogue : ℕ → Type
  Catalogue n = Σ (Words n n) (Legal n)

  catalogue-finite : ∀ n → isFinOrd (Catalogue n)
  catalogue-finite n = isFinOrdΣ (Words n n) (words-finite n n) (Legal n)
    (λ w → DecProp→isFinOrd ((Legal n w , admProp n (decode n w)) , legalDec n w))

  entry : ∀ n → Catalogue n → Adm n
  entry n (w , legal) = decode n w , legal

  covers : ∀ n (I : Adm n) → PT.∥ Σ[ c ∈ Catalogue n ] (entry n c ≡ I) ∥₁
  covers n (w , ok , degree) = PT.∣ (code , (subst Admissible (sym same) ok , cong Weight same ∙ degree)) ,
    Σ≡Prop (admProp n) same ∣₁
    where
    len : length w ≤ n
    len = subst (length w ≤_) degree (length-weight w ok)
    fits : Fits n w
    fits = fits-weight n w (subst (Weight w ≤_) degree ≤-refl)
    code : Words n n
    code = encode n n w len fits
    same : decode n code ≡ w
    same = decode-encode n n w len fits

opaque
  finiteAdm : ∀ n → isFinOrd (Adm n)
  finiteAdm n = finiteDiscreteSurjection (Catalogue n) (catalogue-finite n)
    (Adm n) (discreteAdm n) (entry n) (covers n)
