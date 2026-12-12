{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelHomology where

-- Actual cycles modulo actual boundaries of the finite page differential.
-- The inverse is the specified cycle obtained by inserting units into
-- the removed factors; no choice of representatives or dimensions is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupIso; makeAbGroup)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionParity using (module Free)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelFinite
open import Hopf.StableRecognitionBorelContraction

freeGroup : (A : Type) → AbGroup ℓ-zero
freeGroup A = makeAbGroup {G = F₂ A} zeroF _⊕_ (λ x → x) Q.squash/
  (λ x y z → sym (assoc x y z)) runit double comm

module At (s : Shape) where
  Cycle : Type
  Cycle = Σ[ v ∈ F₂ (Input s) ] (d s v ≡ zeroF)

  BoundaryRelated : Cycle → Cycle → Type
  BoundaryRelated a b = PT.∥ Σ[ w ∈ F₂ (Input s) ] (d s w ≡ fst a ⊕ fst b) ∥₁

  Homology : Type
  Homology = Cycle Q./ BoundaryRelated

  cycle-sum : Cycle → Cycle → Cycle
  cycle-sum (v , closed-v) (w , closed-w) =
    (v ⊕ w) , (add-law (differential s) v w ∙ cong₂ _⊕_ closed-v closed-w)

  zero-cycle : Cycle
  zero-cycle = zeroF , zero-law (differential s)

  inserted-cycle : F₂ (Output s) → Cycle
  inserted-cycle v = ι s v , d-insert s v

  private
    respects : (a b : Cycle) → BoundaryRelated a b → π s (fst a) ≡ π s (fst b)
    respects a b = PT.rec (Q.squash/ _ _) λ { (w , boundary) →
      Free.sum-zero (Output s) (π s (fst a)) (π s (fst b))
        (sym (add-law (delete s) (fst a) (fst b))
        ∙ cong (π s) (sym boundary) ∙ delete-d s w) }

  coordinates : Homology → F₂ (Output s)
  coordinates = Q.rec Q.squash/ (λ a → π s (fst a)) respects

  from-remaining : F₂ (Output s) → Homology
  from-remaining v = Q.[ inserted-cycle v ]

  coordinates-from : (v : F₂ (Output s)) → coordinates (from-remaining v) ≡ v
  coordinates-from = delete-insert s

  from-coordinates : (x : Homology) → from-remaining (coordinates x) ≡ x
  from-coordinates = Q.elimProp (λ _ → Q.squash/ _ _) λ { (v , closed) →
    Q.eq/ _ _ PT.∣ h s v , (cycle-normalization s v closed ∙ comm v (project s v)) ∣₁ }

  homology-iso : Iso Homology (F₂ (Output s))
  Iso.fun homology-iso = coordinates
  Iso.inv homology-iso = from-remaining
  Iso.sec homology-iso = coordinates-from
  Iso.ret homology-iso = from-coordinates

  homology-equivalence : Homology ≃ F₂ (Output s)
  homology-equivalence = isoToEquiv homology-iso

  -- These are specified remaining-basis cycle representatives, needed
  -- when checking that a page comparison induces the next-page map.
  remaining-basis-cycle : Output s → Cycle
  remaining-basis-cycle b = inserted-cycle (single b)

  remaining-basis-value : (b : Output s)
    → coordinates Q.[ remaining-basis-cycle b ] ≡ single b
  remaining-basis-value b = coordinates-from (single b)

  zeroH : Homology
  zeroH = Q.[ zero-cycle ]

  infixl 6 _+H_
  _+H_ : Homology → Homology → Homology
  x +H y = from-remaining (coordinates x ⊕ coordinates y)

  coordinates-zero : coordinates zeroH ≡ zeroF
  coordinates-zero = zero-law (delete s)

  coordinates-add : (x y : Homology)
    → coordinates (x +H y) ≡ coordinates x ⊕ coordinates y
  coordinates-add x y = coordinates-from (coordinates x ⊕ coordinates y)

  -- Thus +H is precisely addition induced from cycle addition in the
  -- image quotient, although its definition uses the explicit inverse.
  add-on-classes : (a b : Cycle) → Q.[ a ] +H Q.[ b ] ≡ Q.[ cycle-sum a b ]
  add-on-classes a b = cong from-remaining (sym (add-law (delete s) (fst a) (fst b)))
    ∙ from-coordinates Q.[ cycle-sum a b ]

  private
    injective : {x y : Homology} → coordinates x ≡ coordinates y → x ≡ y
    injective {x} {y} e = sym (from-coordinates x) ∙ cong from-remaining e ∙ from-coordinates y

    associative : (x y z : Homology) → x +H (y +H z) ≡ (x +H y) +H z
    associative x y z = injective
      (coordinates-add x (y +H z)
      ∙ cong (coordinates x ⊕_) (coordinates-add y z)
      ∙ sym (assoc (coordinates x) (coordinates y) (coordinates z))
      ∙ cong (_⊕ coordinates z) (sym (coordinates-add x y))
      ∙ sym (coordinates-add (x +H y) z))

    unit-right : (x : Homology) → x +H zeroH ≡ x
    unit-right x = injective (coordinates-add x zeroH
      ∙ cong (coordinates x ⊕_) coordinates-zero ∙ runit (coordinates x))

    self-inverse : (x : Homology) → x +H x ≡ zeroH
    self-inverse x = injective (coordinates-add x x ∙ double (coordinates x) ∙ sym coordinates-zero)

    commutative : (x y : Homology) → x +H y ≡ y +H x
    commutative x y = injective (coordinates-add x y
      ∙ comm (coordinates x) (coordinates y) ∙ sym (coordinates-add y x))

  homology-group : AbGroup ℓ-zero
  homology-group = makeAbGroup zeroH _+H_ (λ x → x) Q.squash/
    associative unit-right self-inverse commutative

  homology-group-iso : AbGroupIso homology-group (freeGroup (Output s))
  fst homology-group-iso = homology-iso
  snd homology-group-iso = makeIsGroupHom coordinates-add
