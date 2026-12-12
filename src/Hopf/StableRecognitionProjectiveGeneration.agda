{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionProjectiveGeneration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; isSetℕ; snotz)
open Cubical.Data.Nat.PlusBis using (+'≡+; +'-comm)
open import Cubical.Data.Nat.Order using (≤-refl; ≤-trans; pred-≤-pred; isProp≤; ¬-<-zero)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin using (fzero; fone; Iso-Bool-Fin2)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Cubical.Functions.Surjection using (isSurjection)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupIso)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf as RPG
import Cubical.Cohomology.EilenbergMacLane.Rings.RPinf as RPR
open import LW.CohBase using (H; cupH)
open import Hopf.StableRecognition using (χ; K; ι; classOf; monClass; generator)
open import Hopf.StableRecognitionIndices
open import Hopf.StableRecognitionSums using (F₂; twice)
import Hopf.StableRecognitionParity as Parity
open import Hopf.StableRecognitionTransgression using (excess-positive)
open import Hopf.StableRecognitionUnit using (boolean-detects)
open import Hopf.ZerothSquare using (sq-unit)

-- The full degree-by-degree starting case for geometric generation.
-- This identifies the named monomials of χ with the actual Gysin powers
-- of the projective-space fundamental class, including degree zero.
base : Gen 1
base = [] , tt , ≤-refl

copies : ℕ → List (Gen 1)
copies zero = []
copies (suc n) = base ∷ copies n

copies-sorted : ∀ n → Sorted (copies n)
copies-sorted zero = tt
copies-sorted 1 = tt
copies-sorted (suc (suc n)) = ≤-refl , copies-sorted (suc n)

copies-degree : ∀ n → degree (copies n) ≡ n
copies-degree zero = refl
copies-degree 1 = refl
copies-degree (suc (suc n)) = cong suc (copies-degree (suc n))

power-index : (n : ℕ) → Mon 1 n
power-index n = copies n , copies-sorted n , copies-degree n

opaque
  only-generator : (x : Gen 1) → x ≡ base
  only-generator ([] , ad , low) = Σ≡Prop
    (λ w → isProp× (admissibleProp w) isProp≤) refl
  only-generator ((a ∷ w) , ad , low) = Empty.rec
    (¬-<-zero (≤-trans (excess-positive a w ad) (pred-≤-pred low)))

  only-index : ∀ n (x : Mon 1 n) → x ≡ power-index n
  only-index n (xs , sorted , degree-n) = Σ≡Prop
    (λ ys → isProp× (sortedProp ys) (isSetℕ _ _))
    (every-list xs ∙ cong copies (sym (cong degree (every-list xs) ∙ copies-degree (length xs)) ∙ degree-n))
    where
    every-list : (xs : List (Gen 1)) → xs ≡ copies (length xs)
    every-list [] = refl
    every-list (x ∷ xs) = cong₂ _∷_ (only-generator x) (every-list xs)

private
  base-value : generator base ≡ ι 1
  base-value = sym (transportRefl (generator base))
    ∙ cong (λ p → subst (λ n → H n (K 1)) p (generator base)) (isSetℕ _ _ refl (+-zero 1))
    ∙ sq-unit 1 (ι 1)

  times : (n : ℕ) → H n (K 1) → H (suc n) (K 1)
  times n a = subst (λ k → H k (K 1)) (+'≡+ 1 n) (cupH 1 n (ι 1) a)

  times-transport : ∀ {n k} (p : n ≡ k) (a : H n (K 1))
    → subst (λ k → H k (K 1)) (cong suc p) (times n a)
      ≡ times k (subst (λ k → H k (K 1)) p a)
  times-transport {n} = J (λ k p → (a : H n (K 1))
    → subst (λ k → H k (K 1)) (cong suc p) (times n a)
      ≡ times k (subst (λ k → H k (K 1)) p a))
    (λ a → transportRefl (times n a) ∙ sym (cong (times n) (transportRefl a)))

  times-power : ∀ n → times n (RPR.eRP∞^ n) ≡ RPR.eRP∞^ (suc n)
  times-power n = cong (λ p → subst (λ k → H k (K 1)) p (cupH 1 n (ι 1) (RPR.eRP∞^ n)))
    (isSetℕ _ _ (+'≡+ 1 n) (RPG.+'-suc₁ n))

  first-power : RPR.eRP∞^ 1 ≡ ι 1
  first-power = transportRefl _ ∙ Cup.⌣-1ₕ {G'' = ℤ/2Ring} 1 (ι 1)
    ∙ cong (λ p → subst (λ k → H k (K 1)) p (ι 1)) (isSetℕ _ _ (+'-comm 0 1) refl)
    ∙ transportRefl (ι 1)

opaque
  power-value : ∀ n → classOf (power-index n) ≡ RPR.eRP∞^ n
  power-value zero = transportRefl _
  power-value 1 = transportRefl _ ∙ base-value ∙ sym first-power
  power-value (suc (suc n)) =
    cong (λ g → subst (λ k → H k (K 1)) (cong suc (copies-degree (suc n)))
      (subst (λ k → H k (K 1)) (+'≡+ 1 (degree (copies (suc n))))
        (cupH 1 (degree (copies (suc n))) g (monClass (copies (suc n)))))) base-value
    ∙ times-transport (copies-degree (suc n)) (monClass (copies (suc n)))
    ∙ cong (times (suc n)) (power-value (suc n)) ∙ times-power (suc n)

module At (n : ℕ) where
  private
    module F = Parity.Free (Mon 1 n)
    cohom-code = RPG.HⁿRP∞≅ℤ/2 n
    choose : fst ℤ/2 → F₂ (Mon 1 n)
    choose = ℤ/2-elim Q.[ [] ] Q.[ power-index n ∷ [] ]

    image : ∀ b → χ 1 n (choose b) ≡ Iso.inv (fst cohom-code) b
    image = ℤ/2-elim
      (sym (IsGroupHom.pres1 (snd (invGroupIso cohom-code))))
      (E.rUnitₕ n {G = ℤ/2} (classOf (power-index n))
        ∙ power-value n ∙ sym (RPR.eRP∞^-isGen n))

    bit : Bool → F₂ (Mon 1 n)
    bit false = Q.[ [] ]
    bit true = Q.[ power-index n ∷ [] ]

    value : Bool → H n (K 1)
    value b = χ 1 n (bit b)

    value-different : value true ≡ value false → Empty.⊥
    value-different same = snotz (cong fst (isoFunInjective (invIso (fst cohom-code)) fone fzero
      (sym (image fone) ∙ same ∙ image fzero)))

    bool-code : Iso (H n (K 1)) Bool
    bool-code = compIso (fst cohom-code) (invIso Iso-Bool-Fin2)

    value-equivalence : isEquiv value
    value-equivalence = lCancelIsEquiv (Iso.fun bool-code) value
      (boolean-detects (λ b → Iso.fun bool-code (value b))
        (λ same → value-different (isoFunInjective bool-code _ _ same))) (isoToIsEquiv bool-code)

    normal-list : (xs : List (Mon 1 n)) → Σ[ b ∈ Bool ] (bit b ≡ Q.[ xs ])
    normal-list [] = false , refl
    normal-list (x ∷ xs) with normal-list xs
    ... | false , same = true ,
      (cong (bit true F.⊕F_) same
        ∙ cong (λ y → Q.[ y ∷ [] ] F.⊕F Q.[ xs ]) (sym (only-index n x)))
    ... | true , same = false ,
      (sym (Q.eq/ _ _ (twice (power-index n) []))
        ∙ cong (bit true F.⊕F_) same
        ∙ cong (λ y → Q.[ y ∷ [] ] F.⊕F Q.[ xs ]) (sym (only-index n x)))

    back : H n (K 1) → F₂ (Mon 1 n)
    back a = bit (invEq (value , value-equivalence) a)

    left : ∀ a → back (χ 1 n a) ≡ a
    left = Q.elimProp (λ _ → Q.squash/ _ _) λ xs → finish
      (fst (normal-list xs)) (snd (normal-list xs))
      where
      finish : ∀ {a} b → bit b ≡ a → back (χ 1 n a) ≡ a
      finish b same = cong (λ a → back (χ 1 n a)) (sym same)
        ∙ cong bit (retEq (value , value-equivalence) b) ∙ same

  opaque
    generation : isSurjection (χ 1 n)
    generation a = PT.∣ choose (Iso.fun (fst cohom-code) a) ,
      (image (Iso.fun (fst cohom-code) a) ∙ Iso.ret (fst cohom-code) a) ∣₁

    recognition : isEquiv (χ 1 n)
    recognition = isoToIsEquiv (iso (χ 1 n) back (secEq (value , value-equivalence)) left)

generation : (n : ℕ) → isSurjection (χ 1 n)
generation n = At.generation n

recognition : (n : ℕ) → isEquiv (χ 1 n)
recognition n = At.recognition n
