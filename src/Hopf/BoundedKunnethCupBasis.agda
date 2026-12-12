{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethCupBasis where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (discreteFin; isSetFin)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
open import Hopf.BoundedKunnethExternal using (sumH)
import Hopf.BoundedKunnethCoordinates as Coordinates
import Hopf.BoundedKunnethCohomologyBasis as Basis
import Hopf.BoundedKunnethSphereProduct as Product
import Hopf.BoundedKunnethSphereGroups as Groups
import Hopf.BoundedKunnethSourceSparse as SparseSource
import Hopf.BoundedKunnethGraded as Graded
import Hopf.BoundedKunnethGradedSum as Sum
import Hopf.BoundedKunnethCupEvaluation as Cup
import Hopf.BoundedKunnethCupTransport as Transport

-- Each degree occurs in one block. The chosen cocycles in that block
-- form a basis; all other blocks have zero homotopy in its sphere degree.
module At (B : Pointed₀) (levels a N count : ℕ)
  (left right : Fin levels → ℕ)
  (lower : ∀ s → a ≤ left s)
  (left-positive : ∀ s → 1 ≤ left s) (right-positive : ∀ s → 1 ≤ right s)
  (left-injective : ∀ s t → left s ≡ left t → s ≡ t)
  (grade : ∀ s → left s +' right s ≡ N)
  (chosen : (s : Fin levels) → Basis.At.PointedBasis B (right s))
  (index : Fin count ≃ (Σ[ s ∈ Fin levels ] Fin (Basis.At.PointedBasis.count (chosen s)))) where

  size : Fin levels → ℕ
  size s = Basis.At.PointedBasis.count (chosen s)
  level : Fin count → Fin levels
  level i = index .fst i .fst
  β : (s : Fin levels) → Fin (size s) → B →∙ K (right s)
  β s = Basis.At.PointedBasis.β (chosen s)

  module M = Coordinates.Model B N a count
    (λ i → left (level i)) (λ i → right (level i))
    (λ i → grade (level i)) (λ i → lower (level i))
    (λ i → β (level i) (index .fst i .snd))

  module Row (s₀ : Fin levels) where
    private
      k q : ℕ
      k = left s₀
      q = right s₀
      D : Cup.Data B k q N (grade s₀)
      D = Cup.evaluation B k q (right-positive s₀) N (grade s₀)
      module V = Basis.At B q
      module F = Sum.At (Basis.space q (typ B))
      module R = Transport.At B (Fin levels) left right N grade s₀ D
      module G = Graded.At levels count size index s₀
      module Sparse = SparseSource.At (Fin levels) (Fin count) level s₀ discreteFin
        R.T (λ _ → 1π' k) (Groups.generator-at k , Groups.diagonal-at k (left-positive s₀))
        (λ s different → Groups.off-diagonal-at k (left s) (left-positive s₀) (left-positive s)
          (λ equality → different (left-injective s s₀ equality)))

      product-coordinates : Iso (π' k M.Coordinates) Sparse.Source
      product-coordinates = Product.sphere-product k count (λ i → K (left (level i)))
      source-coordinates : Iso (π' k M.Coordinates) G.Sparse
      source-coordinates = compIso product-coordinates Sparse.coordinates

      row-dec : (s : Fin levels) → Dec (s ≡ s₀) → Fin (size s) → E.coHom q ℤ/2 (typ B)
      row-dec s (yes p) t = subst (λ n → E.coHom n ℤ/2 (typ B)) (cong right p) ST.∣ β s t .fst ∣₂
      row-dec s (no _) t = E.0ₕ q
      rows : (s : Fin levels) → Fin (size s) → E.coHom q ℤ/2 (typ B)
      rows s = row-dec s (discreteFin s s₀)
      module Reorder = G.Sum (Basis.space q (typ B)) rows

      row-on : (t : Fin (size s₀)) → rows s₀ t ≡ ST.∣ β s₀ t .fst ∣₂
      row-on t = choose (discreteFin s₀ s₀)
        where
        choose : (test : Dec (s₀ ≡ s₀)) → row-dec s₀ test t ≡ ST.∣ β s₀ t .fst ∣₂
        choose (no bad) = Empty.rec (bad refl)
        choose (yes p) = cong (λ path → subst (λ n → E.coHom n ℤ/2 (typ B))
          (cong right path) ST.∣ β s₀ t .fst ∣₂) (isSetFin s₀ s₀ p refl)
          ∙ transportRefl ST.∣ β s₀ t .fst ∣₂

      scalar-agrees : (b : Bool) (x : E.coHom q ℤ/2 (typ B)) → R.scalar b x ≡ F.scalar b x
      scalar-agrees false x = refl
      scalar-agrees true x = refl
      scalar-zero : (b : Bool) → F.scalar b (E.0ₕ q) ≡ E.0ₕ q
      scalar-zero false = refl
      scalar-zero true = refl

      response-dec : (s : Fin levels) (t : Fin (size s)) (test : Dec (s ≡ s₀)) (v : Sparse.Bit s)
        → Cup.Data.evaluate D
            (ST.map (Cup.term B (left s) (right s) N (grade s) (β s t) ∘∙_)
              (Iso.inv (Sparse.component s test) v))
        ≡ F.scalar (v .fst) (row-dec s test t)
      response-dec s t (yes p) v = R.matching s p (β s t) (v .fst)
        ∙ scalar-agrees (v .fst) (row-dec s (yes p) t)
      response-dec s t (no bad) v = cong (Cup.Data.evaluate D)
        (Cup.post-zero (K (left s)) B k N (Cup.term B (left s) (right s) N (grade s) (β s t)))
        ∙ Cup.Data.at-zero D ∙ sym (scalar-zero (v .fst))

      response : (i : Fin count) → R.T (level i) → E.coHom q ℤ/2 (typ B)
      response i x = Cup.Data.evaluate D
        (ST.map (Cup.term B (left (level i)) (right (level i)) N (grade (level i))
          (β (level i) (index .fst i .snd)) ∘∙_) x)

      actual : π' k M.Coordinates → π' k M.Y
      actual = ST.map (M.cup-model ∘∙_)
      evaluated : π' k M.Coordinates → E.coHom q ℤ/2 (typ B)
      evaluated x = Cup.Data.evaluate D (actual x)

      sum-formula : (x : π' k M.Coordinates)
        → evaluated x ≡ sumH q count (λ i → response i (Iso.fun product-coordinates x i))
      sum-formula = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        Cup.Data.at-sum D count (M.cup-model ∘∙ f)
          (λ i → Cup.term B (left (level i)) (right (level i)) N (grade (level i))
            (β (level i) (index .fst i .snd))
            ∘∙ Iso.fun (Product.pointed-product (S₊∙ k) count (λ i → K (left (level i)))) f i)
          (λ z b → refl)

      sumH-fold : (n : ℕ) (f : Fin n → E.coHom q ℤ/2 (typ B)) → sumH q n f ≡ F.fold n f
      sumH-fold zero f = refl
      sumH-fold (suc n) f = cong (E._+ₕ_ {n = q} {G = ℤ/2} (f fz))
        (sumH-fold n (λ i → f (fs i)))

      target : G.Sparse → E.coHom q ℤ/2 (typ B)
      target v = Basis.At.PointedBasis.linear (chosen s₀) (G.restrict v)

      formula : (v : G.Sparse) → evaluated (Iso.inv source-coordinates v) ≡ target v
      formula v = sum-formula (Iso.inv source-coordinates v)
        ∙ cong (λ x → sumH q count (λ i → response i (x i)))
          (Iso.sec product-coordinates (Iso.inv Sparse.coordinates v))
        ∙ cong (sumH q count) (funExt λ i → response-dec (level i) (index .fst i .snd)
          (discreteFin (level i) s₀) (v .fst i , v .snd i))
        ∙ sumH-fold count (λ i → F.scalar (v .fst i) (Reorder.row i))
        ∙ sym (F.sum-fold count Reorder.row (v .fst))
        ∙ Reorder.formula v
        ∙ cong (λ row → V.L.sum (size s₀) row (G.restrict v)) (funExt row-on)

      expected : π' k M.Coordinates ≃ E.coHom q ℤ/2 (typ B)
      expected = compEquiv (isoToEquiv source-coordinates)
        (compEquiv G.equivalence (Basis.At.PointedBasis.linear (chosen s₀) , Basis.At.PointedBasis.equivalent (chosen s₀)))

    opaque
      equivalent : isEquiv (ST.map {A = S₊∙ (left s₀) →∙ M.Coordinates} (M.cup-model ∘∙_))
      equivalent = lCancelIsEquiv (Cup.Data.evaluate D) actual
        (subst isEquiv (sym (funExt λ x → sym (cong evaluated (Iso.ret source-coordinates x))
          ∙ formula (Iso.fun source-coordinates x))) (expected .snd)) (Cup.Data.equivalent D)
