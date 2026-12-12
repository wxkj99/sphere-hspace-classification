{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesProductExpansion where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-assoc; +-comm)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+; +'-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import LW.CohBase using (cupH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.GradedFamily using (map-path)
open import Hopf.CartanCoefficientGrades using (module Gr)
open import Hopf.DetectorProduct using (product-degree)
open import Hopf.Dimensions using (pow2)
import Hopf.CriticalEvaluationCore as S
import Hopf.LowValuesProduct as P
import Hopf.LowValuesProductLift as L

-- Keep the elementary interchange of the two cup factors generic.
-- It applies to arbitrary cohomology classes and arbitrary degree paths.
opaque
  swap : {X : Type} (r s n : ℕ) (p : r +' s ≡ n) (q : s +' r ≡ n)
    (u : S.H r X) (v : S.H s X)
    → subst (λ k → S.H k X) p (cupH r s u v)
    ≡ subst (λ k → S.H k X) q (cupH s r v u)
  swap {X} r s n p q u v = G.same
    (sym (G.cast p (cupH r s u v))
      ∙ G.comm (G.tag r u) (G.tag s v) ∙ G.cast q (cupH s r v u))
    where module G = Gr X

  pull-cross : {X Z : Type} (r s n : ℕ) (grade : r +' s ≡ n)
    (f g : Z → X) (α : S.H r X) (β : S.H s X)
    → S.pull n (λ z → f z , g z)
        (subst (λ k → S.H k (X × X)) grade
          (cupH r s (S.pull r fst α) (S.pull s snd β)))
    ≡ subst (λ k → S.H k Z) grade (cupH r s (S.pull r f α) (S.pull s g β))
  pull-cross {X} {Z} r s n grade f g α β = L.pull-cast _ n grade pair
      (cupH r s (S.pull r fst α) (S.pull s snd β))
    ∙ map-path (subst (λ k → S.H k Z) grade)
      (pull-cup r s pair (S.pull r fst α) (S.pull s snd β)
        ∙ cong₂ (cupH r s) (pull-comp r pair fst α) (pull-comp s pair snd β))
    where
    pair : Z → X × X
    pair z = f z , g z

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module R = P.Row j e positive short
  module Lift = L.At j
  open Lift using (a; b; h; X; Lower; UniversalLift; on-product; diagonal)
  n = b + e
  source = X × X
  C : ℕ → Type
  C k = S.H k source
  H : ℕ → Type
  H k = S.H k S.P

  grade : (a + e) +' a ≡ n
  grade = +'≡+ (a + e) a ∙ sym (+-assoc a e a)
    ∙ cong (a +_) (+-comm e a) ∙ +-assoc a a e
    ∙ cong (_+ e) (sym (+'≡+ a a) ∙ product-degree h h)

  reverse-grade : a +' (a + e) ≡ n
  reverse-grade = +'-comm a (a + e) ∙ grade

  left-term : S.H (a + e) X → C n
  left-term α = subst C grade
    (cupH (a + e) a (S.pull (a + e) fst α) (S.pull a snd (S.u j a)))

  right-term : S.H (a + e) X → C n
  right-term β = subst C reverse-grade
    (cupH a (a + e) (S.pull a fst (S.u j a)) (S.pull (a + e) snd β))

  interior : R.Mixed → C n
  interior R.nil = zeroH n
  interior (R.term r s rp sp balance deg α β more) = plusH n
    (subst C deg (cupH (a + r) (a + s)
      (S.pull (a + r) fst α) (S.pull (a + s) snd β))) (interior more)

  -- The finite exterior-product expansion has no vanishing or detector
  -- assertion in its type. Both endpoint coefficients are retained.
  record Shape : Type where
    field
      left right : S.H (a + e) X
      middle : R.Mixed
    sum : C n
    sum = plusH n (plusH n (left-term left) (right-term right)) (interior middle)

  ExpansionFor : UniversalLift → S.H n (S.F j b) → Type
  ExpansionFor T ν = Σ[ r ∈ Shape ] (S.pull n (on-product T) ν ≡ Shape.sum r)

  -- Endpoint comparison is a separate mathematical task. Its errors
  -- are the primary operations already recorded by Correction, and
  -- the two corrections are allowed to differ.
  record EndpointData : Type where
    field
      common : H (a + e)
      left right : R.Correction

  EndpointFor : Lower → Shape → Type
  EndpointFor f r = Σ[ d ∈ EndpointData ]
    ((S.pull (a + e) (f .fst) (Shape.left r)
       ≡ plusH (a + e) (EndpointData.common d) (R.err f (EndpointData.left d)))
     × (S.pull (a + e) (f .fst) (Shape.right r)
       ≡ plusH (a + e) (EndpointData.common d) (R.err f (EndpointData.right d))))

  private
    end : H (a + e) → H n
    end x = subst H grade (cupH (a + e) a x Lift.w)

    opaque
      left-diagonal : ∀ f α → S.pull n (diagonal f) (left-term α)
        ≡ end (S.pull (a + e) (f .fst) α)
      left-diagonal f α = L.pull-cast _ n grade (diagonal f)
          (cupH (a + e) a (S.pull (a + e) fst α) (S.pull a snd (S.u j a)))
        ∙ map-path (subst H grade)
          (pull-cup (a + e) a (diagonal f) (S.pull (a + e) fst α) (S.pull a snd (S.u j a))
            ∙ cong₂ (cupH (a + e) a)
              (pull-comp (a + e) (diagonal f) fst α)
              (pull-comp a (diagonal f) snd (S.u j a) ∙ f .snd))

      right-diagonal : ∀ f β → S.pull n (diagonal f) (right-term β)
        ≡ end (S.pull (a + e) (f .fst) β)
      right-diagonal f β = L.pull-cast _ n reverse-grade (diagonal f)
          (cupH a (a + e) (S.pull a fst (S.u j a)) (S.pull (a + e) snd β))
        ∙ map-path (subst H reverse-grade)
          (pull-cup a (a + e) (diagonal f) (S.pull a fst (S.u j a)) (S.pull (a + e) snd β)
            ∙ cong₂ (cupH a (a + e))
              (pull-comp a (diagonal f) fst (S.u j a) ∙ f .snd)
              (pull-comp (a + e) (diagonal f) snd β))
        ∙ swap a (a + e) n reverse-grade grade Lift.w (S.pull (a + e) (f .fst) β)

      interior-diagonal : ∀ f r → S.pull n (diagonal f) (interior r) ≡ R.mixed f r
      interior-diagonal f R.nil = refl
      interior-diagonal f (R.term r s rp sp balance deg α β more) =
        sym (pull-plus n (diagonal f)
          (subst C deg (cupH (a + r) (a + s) (S.pull (a + r) fst α) (S.pull (a + s) snd β)))
          (interior more))
        ∙ cong₂ (plusH n)
          (L.pull-cast _ n deg (diagonal f)
              (cupH (a + r) (a + s) (S.pull (a + r) fst α) (S.pull (a + s) snd β))
            ∙ map-path (subst H deg)
              (pull-cup (a + r) (a + s) (diagonal f) (S.pull (a + r) fst α) (S.pull (a + s) snd β)
                ∙ cong₂ (cupH (a + r) (a + s))
                  (pull-comp (a + r) (diagonal f) fst α)
                  (pull-comp (a + s) (diagonal f) snd β)))
          (interior-diagonal f more)

  assemble-data : UniversalLift → Lower → Shape → EndpointData → R.Data
  assemble-data T f r d = record
    { f = f
    ; product = Lift.product T f
    ; endpoint = EndpointData.common d
    ; left = EndpointData.left d
    ; right = EndpointData.right d
    ; interior = Shape.middle r
    ; grade = grade
    }

  opaque
    assemble : (T : UniversalLift) (f : Lower) (ν : S.H n (S.F j b))
      (p : ExpansionFor T ν) → EndpointFor f (p .fst) → R.ExpansionFor ν
    assemble T f ν (r , formula) (d , left-eq , right-eq) =
      assemble-data T f r d ,
      (sym (pull-comp n (diagonal f) (on-product T) ν)
        ∙ map-path (S.pull n (diagonal f)) formula
        ∙ sym (pull-plus n (diagonal f)
          (plusH n (left-term (Shape.left r)) (right-term (Shape.right r)))
          (interior (Shape.middle r)))
        ∙ cong₂ (plusH n)
          (sym (pull-plus n (diagonal f) (left-term (Shape.left r)) (right-term (Shape.right r)))
            ∙ cong₂ (plusH n)
              (left-diagonal f (Shape.left r) ∙ map-path end left-eq)
              (right-diagonal f (Shape.right r) ∙ map-path end right-eq))
          (interior-diagonal f (Shape.middle r)))

  Kunneth : Type
  Kunneth = (T : UniversalLift) (ν : S.H n (S.F j b)) → PT.∥ ExpansionFor T ν ∥₁

  Endpoints : Type
  Endpoints = (T : UniversalLift) (ν : S.H n (S.F j b))
    (p : ExpansionFor T ν) (f : Lower) → PT.∥ EndpointFor f (p .fst) ∥₁

  rows : Lift.Vanishing → Kunneth → Endpoints
    → (ν : S.H n (S.F j b)) → PT.∥ R.ExpansionFor ν ∥₁
  rows zeros finite endpoints ν = PT.rec PT.squash₁
    (λ T → PT.rec PT.squash₁
      (λ p → PT.rec PT.squash₁
        (λ f → PT.map (assemble T f ν p) (endpoints T ν p f)) Lift.lower-lift)
      (finite T ν)) (Lift.universal-lift zeros)
