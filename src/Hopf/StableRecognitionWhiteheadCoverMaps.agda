{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadCoverMaps where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (ΣPathP)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethHomotopyGroups as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long

module At (Y : Pointed₀) where
  module W = Tower.At Y

  trunc-map : (a b : ℕ) → a ≤ b
    → Tr.∥ typ Y ∥ (suc b) → Tr.∥ typ Y ∥ (suc a)
  trunc-map a b bound = Tr.rec
    (Connectivity.raise (suc-≤-suc bound) (Tr.isOfHLevelTrunc (suc a))) Tr.∣_∣ₕ

  map : (a b : ℕ) → a ≤ b → W.space∙ b →∙ W.space∙ a
  fst (map a b bound) (y , p) = y , cong (trunc-map a b bound) p
  snd (map a b bound) = refl

  bound-independent : (a b : ℕ) (p q : a ≤ b) → map a b p ≡ map a b q
  bound-independent a b p q = cong (map a b) (isProp≤ p q)

  trunc-identity : (a : ℕ) (z : Tr.∥ typ Y ∥ (suc a))
    → trunc-map a a ≤-refl z ≡ z
  trunc-identity a = Tr.elim
    (λ _ → isOfHLevelPath (suc a) (Tr.isOfHLevelTrunc (suc a)) _ _)
    (λ _ → refl)

  identity : (a : ℕ) → map a a ≤-refl ≡ idfun∙ (W.space∙ a)
  identity a = ΣPathP
    (funExt (λ { (y , p) r → y , (λ q → trunc-identity a (p q) r) }) , refl)

  trunc-composition : (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c)
    (z : Tr.∥ typ Y ∥ (suc c))
    → trunc-map a b ab (trunc-map b c bc z)
      ≡ trunc-map a c (≤-trans ab bc) z
  trunc-composition a b c ab bc = Tr.elim
    (λ _ → isOfHLevelPath (suc c)
      (Connectivity.raise (suc-≤-suc (≤-trans ab bc)) (Tr.isOfHLevelTrunc (suc a))) _ _)
    (λ _ → refl)

  composition : (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c)
    → map a b ab ∘∙ map b c bc ≡ map a c (≤-trans ab bc)
  composition a b c ab bc = ΣPathP
    (funExt (λ { (y , p) r → y , (λ q → trunc-composition a b c ab bc (p q) r) })
      , sym (rUnit refl))

  trunc-adjacent : (a : ℕ) (z : Tr.∥ typ Y ∥ (suc (suc a)))
    → trunc-map a (suc a) ≤-sucℕ z ≡ W.lower-trunc a z
  trunc-adjacent a = Tr.elim
    (λ _ → isOfHLevelPath (suc (suc a))
      (isOfHLevelSuc (suc a) (Tr.isOfHLevelTrunc (suc a))) _ _)
    (λ _ → refl)

  adjacent : (a : ℕ) → map a (suc a) ≤-sucℕ ≡ W.transition∙ a
  adjacent a = ΣPathP
    (funExt (λ { (y , p) r → y , (λ q → trunc-adjacent a (p q) r) }) , refl)

  strict-long : (a t : ℕ)
    → map a (t + a) (≤SumRight {n = a} {k = t}) ≡ Long.At.strict-down Y Y a t
  strict-long a t = refl

  literal-long : (a t : ℕ)
    → map a (t + a) (≤SumRight {n = a} {k = t}) ≡ Long.At.down Y Y a t
  literal-long a t = strict-long a t ∙ Long.At.strict-normalization Y Y a t

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  module T = Tower.Sections B F M

  stage : ℕ → Pointed₀
  stage a = T.Stage a , T.point a

  map : (a b : ℕ) → a ≤ b → stage b →∙ stage a
  fst (map a b bound) u x = fst (At.map (T.mapping x) a b bound) (u x)
  snd (map a b bound) = refl

  bound-independent : (a b : ℕ) (p q : a ≤ b) → map a b p ≡ map a b q
  bound-independent a b p q = cong (map a b) (isProp≤ p q)

  identity : (a : ℕ) → map a a ≤-refl ≡ idfun∙ (stage a)
  fst (identity a r) u x = fst (At.identity (T.mapping x) a r) (u x)
  snd (identity a r) q x = snd (At.identity (T.mapping x) a r) q

  composition : (a b c : ℕ) (ab : a ≤ b) (bc : b ≤ c)
    → map a b ab ∘∙ map b c bc ≡ map a c (≤-trans ab bc)
  fst (composition a b c ab bc r) u x =
    fst (At.composition (T.mapping x) a b c ab bc r) (u x)
  snd (composition a b c ab bc r) q x =
    snd (At.composition (T.mapping x) a b c ab bc r) q

  adjacent : (a : ℕ) → map a (suc a) ≤-sucℕ ≡ (T.transition a , refl)
  fst (adjacent a r) u x = fst (At.adjacent (T.mapping x) a r) (u x)
  snd (adjacent a r) q x = snd (At.adjacent (T.mapping x) a r) q
