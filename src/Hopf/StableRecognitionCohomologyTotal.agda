{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionCohomologyTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroupStr)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.CommRing using (Ring→CommRing)
import Cubical.Algebra.CommRing.Properties as CR
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.Algebra.DirectSum.DirectSumHIT.Properties as DP
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.RingStructure as R
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; T; cupH; pullH; SqH-top)
open import LW.CohKunneth using (coefficient; T-coefficient)
open import LW.CohCartan using (T-Cartan; Cartan-degree)
open import LW.AdemAlgebra using (pull-add; pull-cup)
open import LW.AdemHorner using (RP)
open import LW.AdemRows using (doubleH)
open import Hopf.GeometricAdemExtension using (zeroH; plus)
import Hopf.GeometricAdemExpansion as Square
import Hopf.CartanCoefficientGrades as Grades
import Hopf.CartanCoefficientExtract as Native

-- The direct sum only removes transport bookkeeping. Every generator
-- remains an actual ordinary cohomology class, and homogeneous equality
-- reflects back into that cohomology group.
module On (X : Type) where
  ring = R.H*R ℤ/2Ring X
  Total = ring .fst
  str : ∀ n → AbGroupStr (H n X)
  str n = E.coHomGr n ℤ/2 X .snd
  open RingStr (ring .snd) public using () renaming
    (0r to z; 1r to one; _+_ to _⊞_; _·_ to _⊗_; is-set to setTotal;
     +Assoc to add-assoc; +IdR to add-unit; +IdL to unit-add;
     +Comm to add-comm; ·Assoc to mul-assoc; ·IdR to mul-unit;
     ·IdL to unit-mul; ·DistL+ to add-mul; ·DistR+ to mul-add)
  embed : ∀ {n} → H n X → Total
  embed {n} = DS.base n
  embed-zero : ∀ n → embed (zeroH n) ≡ z
  embed-zero = DS.base-neutral
  embed-add : ∀ n (x y : H n X) → embed (plus n x y) ≡ embed x ⊞ embed y
  embed-add n x y = sym (DS.base-add n x y)
  embed-cast : ∀ {n m} (p : n ≡ m) (x : H n X)
    → embed (subst (λ n → H n X) p x) ≡ embed x
  embed-cast p x i = embed (subst-filler (λ n → H n X) p x (~ i))
  injective : ∀ {n} {x y : H n X} → embed x ≡ embed y → x ≡ y
  injective = DP.DecIndec-BaseProperties.base-inj ℕ discreteℕ (λ n → H n X) str

  module G = Grades.Gr X
  forget : G.G → Total
  forget (n , x) = embed x

  shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
  shuffle a b c d = sym (add-assoc a b (c ⊞ d)) ∙ cong (a ⊞_)
    (add-assoc b c d ∙ cong (_⊞ d) (add-comm b c) ∙ sym (add-assoc c b d))
    ∙ add-assoc a c (b ⊞ d)

  opaque
    mul-comm : ∀ x y → x ⊗ y ≡ y ⊗ x
    mul-comm = DS.DS-Ind-Prop.f ℕ (λ n → H n X) str
      (λ x → ∀ y → x ⊗ y ≡ y ⊗ x) (λ _ → isPropΠ λ _ → setTotal _ _)
      (DS.DS-Ind-Prop.f ℕ (λ n → H n X) str
        (λ y → z ⊗ y ≡ y ⊗ z) (λ _ → setTotal _ _) refl (λ _ _ → refl)
        (λ {x} {y} p q → sym (add-unit z) ∙ cong₂ _⊞_ p q))
      (λ n x → DS.DS-Ind-Prop.f ℕ (λ n → H n X) str
        (λ y → embed x ⊗ y ≡ y ⊗ embed x) (λ _ → setTotal _ _) refl
        (λ m y → cong forget (G.comm (G.tag n x) (G.tag m y)))
        (λ p q → cong₂ _⊞_ p q))
      (λ {x} {y} p q v → cong₂ _⊞_ (p v) (q v) ∙ sym (mul-add v x y))

    double : ∀ x → x ⊞ x ≡ z
    double = DS.DS-Ind-Prop.f ℕ (λ n → H n X) str
      (λ x → x ⊞ x ≡ z) (λ _ → setTotal _ _) (add-unit z)
      (λ n x → DS.base-add n x x ∙ cong embed (doubleH n x) ∙ embed-zero n)
      (λ {x} {y} p q → shuffle x y x y ∙ cong₂ _⊞_ p q ∙ add-unit z)

    square-add : ∀ x y → (x ⊞ y) ⊗ (x ⊞ y) ≡ (x ⊗ x) ⊞ (y ⊗ y)
    square-add x y = add-mul x y (x ⊞ y)
      ∙ cong₂ _⊞_ (mul-add x x y) (mul-add y x y)
      ∙ cong (λ v → (x ⊗ x ⊞ x ⊗ y) ⊞ (v ⊞ y ⊗ y)) (mul-comm y x)
      ∙ sym (add-assoc (x ⊗ x) (x ⊗ y) (x ⊗ y ⊞ y ⊗ y))
      ∙ cong (x ⊗ x ⊞_) (add-assoc (x ⊗ y) (x ⊗ y) (y ⊗ y)
        ∙ cong (_⊞ y ⊗ y) (double (x ⊗ y)) ∙ unit-add (y ⊗ y))

    mul-shuffle : ∀ a b c d → (a ⊗ b) ⊗ (c ⊗ d) ≡ (a ⊗ c) ⊗ (b ⊗ d)
    mul-shuffle a b c d = sym (mul-assoc a b (c ⊗ d)) ∙ cong (a ⊗_)
      (mul-assoc b c d ∙ cong (_⊗ d) (mul-comm b c) ∙ sym (mul-assoc c b d))
      ∙ mul-assoc a c (b ⊗ d)

  power : ℕ → Total → Total
  power n x = CR.Exponentiation._^_ (Ring→CommRing ring mul-comm) x n

  power-add : ∀ n m x → power n x ⊗ power m x ≡ power (n + m) x
  power-add zero m x = unit-mul (power m x)
  power-add (suc n) m x = sym (mul-assoc x (power n x) (power m x))
    ∙ cong (x ⊗_) (power-add n m x)

  power-product : ∀ n x y → power n (x ⊗ y) ≡ power n x ⊗ power n y
  power-product n x y = CR.Exponentiation.^-ldist-· (Ring→CommRing ring mul-comm) x y n

module Pull {X Y : Type} (f : X → Y) where
  module A = On Y
  module B = On X
  map : A.Total → B.Total
  map = DS.DS-Rec-Set.f ℕ (λ n → H n Y) A.str B.Total B.setTotal B.z
    (λ n x → B.embed (pullH n f x)) B._⊞_ B.add-assoc B.add-unit B.add-comm
    (λ n → B.embed-zero n)
    (λ n x y → DS.base-add n (pullH n f x) (pullH n f y)
      ∙ cong B.embed (sym (pull-add n f x y)))

  opaque
    product : ∀ x y → map (x A.⊗ y) ≡ map x B.⊗ map y
    product = DS.DS-Ind-Prop.f ℕ (λ n → H n Y) A.str
      (λ x → ∀ y → map (x A.⊗ y) ≡ map x B.⊗ map y)
      (λ _ → isPropΠ λ _ → B.setTotal _ _) (λ _ → refl)
      (λ n x → DS.DS-Ind-Prop.f ℕ (λ n → H n Y) A.str
        (λ y → map (A.embed x A.⊗ y) ≡ map (A.embed x) B.⊗ map y)
        (λ _ → B.setTotal _ _) refl
        (λ m y → cong B.embed (pull-cup n m f x y))
        (λ p q → cong₂ B._⊞_ p q))
      (λ p q y → cong₂ B._⊞_ (p y) (q y))

  power : ∀ n x → map (A.power n x) ≡ B.power n (map x)
  power zero x = refl
  power (suc n) x = product x (A.power n x) ∙ cong (map x B.⊗_) (power n x)

module TotalSquare (X : Type) where
  module A = On X
  module B = On (RP × X)
  private
    zero-total : ∀ n → T n (zeroH {X} n) ≡ zeroH (n +' n)
    zero-total n = cong (T n) (sym (E.lUnitₕ n (zeroH n)))
      ∙ Square.Total.T-add X n (zeroH n) (zeroH n)
      ∙ doubleH (n +' n) (T n (zeroH n))

  map : A.Total → B.Total
  map = DS.DS-Rec-Set.f ℕ (λ n → H n X) A.str B.Total B.setTotal B.z
    (λ n x → B.embed (T n x)) B._⊞_ B.add-assoc B.add-unit B.add-comm
    (λ n → cong B.embed (zero-total n) ∙ B.embed-zero (n +' n))
    (λ n x y → DS.base-add (n +' n) (T n x) (T n y)
      ∙ cong B.embed (sym (Square.Total.T-add X n x y)))

  unit : map A.one ≡ B.one
  unit = cong B.embed (Native.Native.detect X 0 row (T 0 (Cup.1ₕ {G'' = ℤ/2Ring})) agree)
    where
    row : ∀ n → H n X
    row zero = Cup.1ₕ {G'' = ℤ/2Ring}
    row (suc n) = zeroH (suc n)
    agree : ∀ n (p : n ≤ 0) → coefficient 0 n p (T 0 (Cup.1ₕ {G'' = ℤ/2Ring})) ≡ row n
    agree zero p = cong (λ q → coefficient 0 0 q (T 0 (Cup.1ₕ {G'' = ℤ/2Ring})))
      (isProp≤ p ≤-refl) ∙ T-coefficient 0 0 ≤-refl (Cup.1ₕ {G'' = ℤ/2Ring})
      ∙ SqH-top 0 (Cup.1ₕ {G'' = ℤ/2Ring}) ∙ Cup.1ₕ-⌣ {G'' = ℤ/2Ring} 0 _
    agree (suc n) p = Empty.rec (¬-<-zero p)

  opaque
    product : ∀ x y → map (x A.⊗ y) ≡ map x B.⊗ map y
    product = DS.DS-Ind-Prop.f ℕ (λ n → H n X) A.str
      (λ x → ∀ y → map (x A.⊗ y) ≡ map x B.⊗ map y)
      (λ _ → isPropΠ λ _ → B.setTotal _ _) (λ _ → refl)
      (λ n x → DS.DS-Ind-Prop.f ℕ (λ n → H n X) A.str
        (λ y → map (A.embed x A.⊗ y) ≡ map (A.embed x) B.⊗ map y)
        (λ _ → B.setTotal _ _) refl
        (λ m y → cong B.embed (T-Cartan n m x y)
          ∙ B.embed-cast (Cartan-degree n m) (cupH (n +' n) (m +' m) (T n x) (T m y)))
        (λ p q → cong₂ B._⊞_ p q))
      (λ p q y → cong₂ B._⊞_ (p y) (q y))

  power : ∀ n x → map (A.power n x) ≡ B.power n (map x)
  power zero x = unit
  power (suc n) x = product x (A.power n x) ∙ cong (map x B.⊗_) (power n x)
