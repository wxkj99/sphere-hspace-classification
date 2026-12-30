{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Adem where

open import Basics
open import LW.CohBase using (H)
open import Hopf.Squares public
open import Hopf.Adem.Coefficient using (support)
import Hopf.Adem.Relation as GA
import Hopf.Adem.Master as GM
open import Hopf.Adem.Binary using (norm; head)
open import Hopf.Adem.Parity using (all-ones)
open import Hopf.Dimensions using (pow2; positive-pred; pow2-positive)
open import Hopf.ModTwo public using (module Linear; distribute)
open GA public using (module Words)

power-head : ∀ j a → a < pow2 j → norm a (pow2 j) 0 ≡ true
power-head j a p = cong (head a) (sym (positive-pred (pow2 j) (pow2-positive j))) ∙ all-ones j a p

opaque
  normalize : ∀ {X : Type} m N (x : H m X) a b → m + (a + b) ≡ N
    → Words.pair m N x b ≡ Linear.expand {X} N (a + b) (Words.pair m N x) (norm a b)
  normalize {X} m N x a b e = J (λ n _ →
      Words.pair m n x b ≡ Linear.expand {X} n (a + b) (Words.pair m n x) (norm a b))
    (GA.Relation.normalize m a b x (GM.Actual.equalRows m a b x)) (+-comm (a + b) m ∙ e)

module _ {X : Type} (m N : ℕ) (x : H m X) (a b : ℕ) where
  open Words m N x renaming (pair to f)
  open Linear {X} N using (scale; expand; runit)
  private w = norm a b

  -- The i=0 term is Sq^(a+b). Only positive i ≤ a/2 need examination.
  head-term : m + (a + b) ≡ N
    → (∀ i → 0 < i → i + i ≤ a → w i ≡ true → f i ≡ zeroH N)
    → componentH (m + b) N (sqClass m b x) ≡ scale (w 0) (componentH m N x)
  head-term e van = cong (λ n → componentH n N (componentH m n x)) (+-comm m b)
    ∙ normalize m N x a b e ∙ trim (a + b)
    ∙ cong (scale (w 0)) (cong (componentH m N) (native-unit m x))
    where
    term : ∀ i c → w (suc i) ≡ c → scale c (f (suc i)) ≡ zeroH N
    term i false _ = refl
    term i true eq = van (suc i) zero-<suc (support a b _ eq) eq

    trim : ∀ k → expand k f w ≡ scale (w 0) (f 0)
    trim zero = refl
    trim (suc k) = cong₂ (plus N) (trim k) (term k _ refl) ∙ runit _
