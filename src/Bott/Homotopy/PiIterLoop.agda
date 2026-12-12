{-# OPTIONS --cubical --safe #-}
module Bott.Homotopy.PiIterLoop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.Transport
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Properties using (+-suc)
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.WhiteheadsLemma using (PathPΩ^→Ω)

private
  variable
    ℓ ℓ' : Level

-- π-level functoriality, all degrees (library πFun only covers suc n)
π→ : (n : ℕ) {A : Pointed ℓ} {B : Pointed ℓ'} (f : A →∙ B) → π n A → π n B
π→ n f = ST.map (fst (Ω^→ n f))

-- transporting along a PathP of function types
private
  pathPLem : {X X' Y Y' : Type ℓ} (p : X ≡ X') (q : Y ≡ Y')
    (F : X → Y) (G : X' → Y')
    → PathP (λ i → p i → q i) F G
    → ∀ x' → transport (sym q) (G x') ≡ F (transport (sym p) x')
  pathPLem {X = X} {Y = Y} p q F G =
    J (λ X' p → ∀ (G : X' → _) → PathP (λ i → p i → _) F G
                 → ∀ x' → transport (sym q) (G x') ≡ F (transport (sym p) x'))
      (J (λ Y' q → ∀ (G : X → Y') → PathP (λ i → X → q i) F G
                 → ∀ x' → transport (sym q) (G x') ≡ F (transport (sym refl) x'))
         (λ G P x' → transportRefl (G x') ∙ (λ i → P (~ i) x') ∙ cong F (sym (transportRefl x')))
         q)
      p G
    where _ = Y

-- one-step naturality: inv(flipΩ) ∘ Ω^→ n (Ω→ g) ≡ Ω^→ (suc n) g
flipNat : {A B : Pointed ℓ} (n : ℕ) (g : A →∙ B) (x : typ ((Ω^ n) (Ω A)))
  → Iso.inv (flipΩIso {A = B} n) (fst ((Ω^→ n) (Ω→ g)) x)
  ≡ fst ((Ω^→ (suc n)) g) (Iso.inv (flipΩIso {A = A} n) x)
flipNat {A = A} {B = B} n g x =
  sym (pathLem) 
  where
  pathLem : fst ((Ω^→ (suc n)) g) (Iso.inv (flipΩIso {A = A} n) x)
          ≡ Iso.inv (flipΩIso {A = B} n) (fst ((Ω^→ n) (Ω→ g)) x)
  pathLem = sym (pathPLem (cong fst (flipΩPath {A = A} n)) (cong fst (flipΩPath {A = B} n))
                  (fst ((Ω^→ (suc n)) g)) (fst ((Ω^→ n) (Ω→ g)))
                  (λ i → fst (PathPΩ^→Ω n g i)) x)

Iso-πΩ-π-nat : {A B : Pointed ℓ} (n : ℕ) (g : A →∙ B) (x : π n (Ω A))
  → Iso.fun (Iso-πΩ-π {A = B} n) (π→ n (Ω→ g) x)
  ≡ π→ (suc n) g (Iso.fun (Iso-πΩ-π {A = A} n) x)
Iso-πΩ-π-nat n g =
  ST.elim (λ _ → isSetPathImplicit) (λ p → cong ∣_∣₂ (flipNat n g p))

-- reindexing π along m ≡ k
πIdx : {A : Pointed ℓ} {m k : ℕ} → m ≡ k → Iso (π m A) (π k A)
πIdx {A = A} p = pathToIso (cong (λ j → π j A) p)

πIdx-nat : {A B : Pointed ℓ} (f : A →∙ B) {m k : ℕ} (p : m ≡ k) (x : π m A)
  → Iso.fun (πIdx {A = B} p) (π→ m f x) ≡ π→ k f (Iso.fun (πIdx {A = A} p) x)
πIdx-nat {A = A} {B = B} f {m} = J (λ k p → ∀ x → Iso.fun (πIdx {A = B} p) (π→ m f x)
                              ≡ π→ k f (Iso.fun (πIdx {A = A} p) x))
  (λ x → transportRefl _ ∙ cong (π→ m f) (sym (transportRefl x)))

-- iterated: π_n(Ω^r A) ≅ π_{r+n}(A)
PiΩ^ : (n r : ℕ) (A : Pointed ℓ) → Iso (π n ((Ω^ r) A)) (π (r + n) A)
PiΩ^ n zero A = idIso
PiΩ^ n (suc r) A =
  compIso (Iso-πΩ-π {A = (Ω^ r) A} n)
   (compIso (PiΩ^ (suc n) r A) (πIdx (+-suc r n)))

-- naturality
PiΩ^-nat : (n r : ℕ) {A B : Pointed ℓ} (f : A →∙ B) (x : π n ((Ω^ r) A))
  → Iso.fun (PiΩ^ n r B) (π→ n (Ω^→ r f) x)
  ≡ π→ (r + n) f (Iso.fun (PiΩ^ n r A) x)
PiΩ^-nat n zero f x = refl
PiΩ^-nat n (suc r) {A} {B} f x =
  cong (Iso.fun (πIdx (+-suc r n)) ∘ Iso.fun (PiΩ^ (suc n) r B))
       (Iso-πΩ-π-nat {A = (Ω^ r) A} {B = (Ω^ r) B} n (Ω^→ r f) x)
  ∙ cong (Iso.fun (πIdx (+-suc r n)))
       (PiΩ^-nat (suc n) r f (Iso.fun (Iso-πΩ-π n) x))
  ∙ πIdx-nat {A = A} {B = B} f (+-suc r n) (Iso.fun (PiΩ^ (suc n) r A) (Iso.fun (Iso-πΩ-π n) x))
