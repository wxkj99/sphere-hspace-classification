{-# OPTIONS --safe --lossy-unification #-}
module Hopf.HopfCoproductRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Data.Nat using (ℕ; +-comm)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Pushout as PO
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; cupH; pullH; SqH; SqH-top)
open import LW.AdemAlgebra using (pull-cup; degree-loop)
open import LW.StableAlgebra using (pull-add)
open import Hopf.GeometricAdemExtension using (zeroH; plus)
open import Hopf.GeometricAdemExpansion using (square; square-in)
open import Hopf.LoopingAction using (τ; τ-square)
open import Hopf.BarSplittingLinear using (Space)
open import Hopf.BoundedKunnethCohomologyBasis using (space)
import Hopf.LoopPrimitive as Primitive
import Hopf.HopfCofiberSequence as Sequence
import Hopf.HopfReducedProduct as Reduced
import Hopf.HopfConnectingNormalization as Normalization

module At (X : Pointed₀) (connected : isConnected 4 (typ X))
  (f : typ X → EM ℤ/2 3) where
  module S = Sequence.At X connected
  module R = Reduced.At X connected
  module N = Normalization.ForMap X connected f
  module P = Primitive.At X
  G : Type
  G = typ (Ω X)
  u : H 3 (typ X)
  u = ST.∣ f ∣₂
  x : H 2 G
  x = τ X 2 u
  x² : H 4 G
  x² = cupH 2 2 x x
  cross : H 4 (G × G)
  cross = cupH 2 2 (pullH 2 fst x) (pullH 2 snd x)
  scale : Bool → H 4 G → H 4 G
  scale false a = zeroH 4
  scale true a = a
  D : H 4 G → H 4 (G × G)
  D a = plus 4 (pullH 4 fst a) (plus 4 (pullH 4 R.opposite a) (pullH 4 snd a))

  private
    module V = Space (space 4 (G × G))
    swap : G × G → G × G
    swap (a , b) = b , a
    diagonal : G → G × G
    diagonal a = a , a
    shuffle : ∀ a b c d → (a V.⊞ b) V.⊞ (c V.⊞ d) ≡ (a V.⊞ c) V.⊞ (b V.⊞ d)
    shuffle a b c d = sym (V.assoc a b (c V.⊞ d)) ∙ cong (a V.⊞_)
      (V.assoc b c d ∙ cong (V._⊞ d) (V.comm b c) ∙ sym (V.assoc c b d))
      ∙ V.assoc a c (b V.⊞ d)
    pull-comp : ∀ {A B C : Type} n (g : A → B) (h : B → C) (z : H n C)
      → pullH n g (pullH n h z) ≡ pullH n (λ a → h (g a)) z
    pull-comp n g h = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
    diagonal-first : ∀ n (z : H n G) → pullH n diagonal (pullH n fst z) ≡ z
    diagonal-first n = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
    diagonal-second : ∀ n (z : H n G) → pullH n diagonal (pullH n snd z) ≡ z
    diagonal-second n = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
    top : (z : H 2 G) → square 2 2 z ≡ cupH 2 2 z z
    top z = square-in 2 2 ≤-refl z
      ∙ degree-loop (λ d → H d G) 4 (+'≡+ 2 2 ∙ +-comm 2 2) (SqH 2 2 ≤-refl z)
      ∙ SqH-top 2 z

  opaque
    opposite-primitive : ∀ n (z : H n G) → P.Primitive n z
      → pullH n R.opposite z ≡ plus n (pullH n fst z) (pullH n snd z)
    opposite-primitive n z prim = sym (pull-comp n swap P.multiply z)
      ∙ cong (pullH n swap) prim
      ∙ pull-add n swap (pullH n fst z) (pullH n snd z)
      ∙ cong₂ (plus n) (pull-comp n swap fst z) (pull-comp n swap snd z)
      ∙ E.commₕ n (pullH n snd z) (pullH n fst z)

  opaque
    D-primitive : (z : H 4 G) → P.Primitive 4 z → D z ≡ zeroH 4
    D-primitive z prim = cong (λ t → a V.⊞ (t V.⊞ b)) (opposite-primitive 4 z prim)
      ∙ cong (a V.⊞_) (sym (V.assoc a b b) ∙ cong (a V.⊞_) (V.double b) ∙ V.runit a)
      ∙ V.double a
      where
      a b : H 4 (G × G)
      a = pullH 4 fst z
      b = pullH 4 snd z

  opaque
    x²-primitive : P.Primitive 4 x²
    x²-primitive = subst (P.Primitive 4) (τ-square X 2 2 u ∙ top x)
      (P.suspension-primitive 4 (square 3 2 u))

  opaque
    D-plus : ∀ a b → D (plus 4 a b) ≡ plus 4 (D a) (D b)
    D-plus a b = cong₂ (plus 4) (pull-add 4 fst a b)
        (cong₂ (plus 4) (pull-add 4 R.opposite a b) (pull-add 4 snd a b))
      ∙ cong ((pullH 4 fst a V.⊞ pullH 4 fst b) V.⊞_)
        (shuffle (pullH 4 R.opposite a) (pullH 4 R.opposite b) (pullH 4 snd a) (pullH 4 snd b))
      ∙ shuffle (pullH 4 fst a) (pullH 4 fst b)
        (pullH 4 R.opposite a V.⊞ pullH 4 snd a) (pullH 4 R.opposite b V.⊞ pullH 4 snd b)

    D-zero : D (zeroH 4) ≡ zeroH 4
    D-zero = V.unit (zeroH 4 V.⊞ zeroH 4) ∙ V.unit (zeroH 4)

    D-scale-square : ∀ b → D (scale b x²) ≡ zeroH 4
    D-scale-square false = D-zero
    D-scale-square true = D-primitive x² x²-primitive

    cross-nonzero : ¬ (x² ≡ zeroH 4) → ¬ (cross ≡ zeroH 4)
    cross-nonzero nonzero killed = nonzero (sym diagonal-cross ∙ cong (pullH 4 diagonal) killed)
      where
      diagonal-cross : pullH 4 diagonal cross ≡ x²
      diagonal-cross = pull-cup 2 2 diagonal (pullH 2 fst x) (pullH 2 snd x)
        ∙ cong₂ (cupH 2 2) (diagonal-first 2 x) (diagonal-second 2 x)

  -- The source of the actual Hopf connecting map has a nonzero cross
  -- class in its kernel. A two-element H⁴ basis therefore forces the
  -- second generator, rather than the primitive square, to hit it.
  opaque
    recognize : (a : H 4 G)
      → ((z : H 4 G) → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
          (z ≡ plus 4 (scale λ₂ x²) (scale η a)))
      → cupH 3 3 u u ≡ zeroH 6 → ¬ (x² ≡ zeroH 4)
      → D a ≡ cross
    recognize a classify square-zero nonzero = PT.rec (ST.squash₂ _ _) use
      (S.kernel-δ N.cross (N.boundary ∙ square-zero))
      where
      use : Σ[ z ∈ H 4 G ] (S.reduced z ≡ N.cross) → D a ≡ cross
      use (z , image) = choose (classify z)
        where
        image' : D z ≡ cross
        image' = sym (R.product-formula z) ∙ cong (pullH 4 PO.inr) image ∙ N.restriction
        choose : (Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
          (z ≡ plus 4 (scale λ₂ x²) (scale η a))) → D a ≡ cross
        choose (λ₂ , false , eq) = Empty.rec (cross-nonzero nonzero
          (sym image' ∙ cong D eq ∙ D-plus (scale λ₂ x²) (zeroH 4)
            ∙ cong₂ (plus 4) (D-scale-square λ₂) D-zero ∙ V.unit (zeroH 4)))
        choose (λ₂ , true , eq) = sym
          (cong D eq ∙ D-plus (scale λ₂ x²) a
            ∙ cong (V._⊞ D a) (D-scale-square λ₂) ∙ V.unit (D a)) ∙ image'

    solve : (a : H 4 G) → D a ≡ cross
      → pullH 4 R.opposite a ≡ plus 4 (pullH 4 fst a) (plus 4 (pullH 4 snd a) cross)
    solve a image = sym (V.runit m)
      ∙ cong (m V.⊞_) (sym (V.double r)) ∙ V.assoc m r r
      ∙ cong (V._⊞ r) (sym (V.twice l (m V.⊞ r)))
      ∙ cong (λ z → (l V.⊞ z) V.⊞ r) image
      ∙ sym (V.assoc l cross r) ∙ cong (l V.⊞_) (V.comm cross r)
      where
      l r m : H 4 (G × G)
      l = pullH 4 fst a
      r = pullH 4 snd a
      m = pullH 4 R.opposite a
