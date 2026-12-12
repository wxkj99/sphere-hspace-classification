{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedCyclePresentation where

-- The Z/B presentation is proved directly for the actual indexed
-- derived windows. No direct sum over infinitely many positions,
-- choice of representatives, or extension to negative pi is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.LinearMapDifference using (subtract-reassemble)
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionFiniteComparison using (module Boundary)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedCycleData as Data

module Construction {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module Raw = Data.Data C
  open Raw using (module O; module S; module N; module Z; module K;
    Source; Middle; Target; root-j; root-k; j-cover; j-cover-onto;
    k-inclusion; k-inclusion-injective; j-cycle; boundary; forget)

  record Presentation (s a k : ℕ) : Type ℓ where
    field
      page : LeftModuleHom (Z.module-of s a k) (S.E s a k)
      j-value : ∀ x → fst page (fst (j-cycle s a k) x)
        ≡ fst (S.j s a k) (fst (j-cover s a k) x)
      k-value : ∀ x → fst (k-inclusion s a k) (fst (S.k s a k) (fst page x))
        ≡ fst (root-k s a k) (fst x)
      onto : isSurjection (fst page)
      exact : ExactAt (boundary s a k) page

  initial : (a k : ℕ) → Presentation zero a k
  initial a k .Presentation.page = Z.inclusion zero a k
  initial a k .Presentation.j-value x = refl
  initial a k .Presentation.k-value x = refl
  initial a k .Presentation.onto x = PT.∣ (x , PT.∣ fst (O.k a k) x , refl ∣₁) , refl ∣₁
  initial a k .Presentation.exact .ExactAt.zero x = cong (fst (O.j a k)) (snd x)
    ∙ IsLeftModuleHom.pres0 (snd (O.j a k))
  initial a k .Presentation.exact .ExactAt.preimage x vanishes =
    PT.∣ (LeftModuleStr.0m (snd (O.D a (suc k))) , refl) , Z.path zero a k
      (IsLeftModuleHom.pres0 (snd (O.j a k)) ∙ sym vanishes) ∣₁

  module Step (s : ℕ) (previous : (a k : ℕ) → Presentation s a k) (a k : ℕ) where
    private
      c = suc (s + a)
      n = suc (s + c)
      old = previous c (suc k)
      f = Presentation.page old
      ki = k-inclusion s c (suc k)
      co = j-cover s c (suc k)
      coordinate = N.step-coordinate s c k
      j = S.j s c (suc k)
      kC = S.k s c (suc k)
      iL = S.i s (s + a) (suc (suc k))
      kL = S.k s a (suc (suc k))
      iN = S.i s n (suc k)
      jN = S.j s n k
      module f = IsLeftModuleHom (snd f)
      module co = IsLeftModuleHom (snd co)
      module EC = LeftModuleStr (snd (S.E s c (suc k)))
      module RawE = LeftModuleStr (snd (Middle s c (suc k)))
      module RawD = LeftModuleStr (snd (Source s c (suc k)))
      module DC = LeftModuleStr (snd (S.D s c (suc (suc k))))
      module raw-j = IsLeftModuleHom (snd (root-j s c (suc k)))
    module Native = N.Next s a k
    module H = Native.H

    forget-value : LeftModuleHom (Z.module-of (suc s) a k) (S.E s c (suc k))
    forget-value = compLeftModuleHom (forget s a k) f

    cycle : ∀ x → fst Native.down (fst forget-value x)
      ≡ LeftModuleStr.0m (snd (S.E s n k))
    cycle x = PT.rec (LeftModuleStr.is-set (snd (S.E s n k)) _ _) from-lift (snd x)
      where
      from-lift : fiber (fst (k-inclusion (suc s) a k)) (fst (root-k (suc s) a k) (fst x))
        → fst Native.down (fst forget-value x) ≡ LeftModuleStr.0m (snd (S.E s n k))
      from-lift (y , py) = PT.rec (LeftModuleStr.is-set (snd (S.E s n k)) _ _)
        (λ { (w , pw) → cong (fst jN) (same ∙ sym pw)
          ∙ ExactAt.zero (S.i-j s n k) w }) (snd native)
        where
        native = fst (LinearIso.forward coordinate) y
        same : fst kC (fst forget-value x) ≡ fst native
        same = k-inclusion-injective s c (suc k) _ _
          (Presentation.k-value old (fst (forget s a k) x) ∙ sym py)

    to-cycle : LeftModuleHom (Z.module-of (suc s) a k) H.Cycles.H₁-module
    fst to-cycle x = fst forget-value x , cycle x
    snd to-cycle .IsLeftModuleHom.pres0 = H.Cycles.cycle-path
      (IsLeftModuleHom.pres0 (snd forget-value))
    snd to-cycle .IsLeftModuleHom.pres+ x y = H.Cycles.cycle-path
      (IsLeftModuleHom.pres+ (snd forget-value) x y)
    snd to-cycle .IsLeftModuleHom.pres- x = H.Cycles.cycle-path
      (IsLeftModuleHom.pres- (snd forget-value) x)
    snd to-cycle .IsLeftModuleHom.pres⋆ r x = H.Cycles.cycle-path
      (IsLeftModuleHom.pres⋆ (snd forget-value) r x)

    next-page : LeftModuleHom (Z.module-of (suc s) a k) (S.E (suc s) a k)
    next-page = compLeftModuleHom to-cycle H.Quotient.class-map

    next-j-value : ∀ x → fst next-page (fst (j-cycle (suc s) a k) x)
      ≡ fst (S.j (suc s) a k) (fst (j-cover (suc s) a k) x)
    next-j-value x = cong H.cycle-class (H.Cycles.cycle-path
      (cong (fst f) (Z.path s c (suc k) refl) ∙ Presentation.j-value old x))

    next-k-value : ∀ x
      → fst (k-inclusion (suc s) a k) (fst (S.k (suc s) a k) (fst next-page x))
        ≡ fst (root-k (suc s) a k) (fst x)
    next-k-value x = cong (λ z → fst ki (fst z))
      (LinearIso.section coordinate (fst Native.k-cycle (fst to-cycle x)))
      ∙ Presentation.k-value old (fst (forget s a k) x)

    next-onto : isSurjection (fst next-page)
    next-onto = SQ.elimProp (λ _ → PT.isPropPropTrunc) on-cycle
      where
      on-cycle : (y : H.Cycles.H₁) → PT.∥ fiber (fst next-page) (H.cycle-class y) ∥₁
      on-cycle y = PT.rec PT.isPropPropTrunc from-old (Presentation.onto old (fst y))
        where
        from-old : fiber (fst f) (fst y)
          → PT.∥ fiber (fst next-page) (H.cycle-class y) ∥₁
        from-old (z , pz) = PT.map from-next-lift
          (ExactAt.preimage (S.i-j s n k) (fst kC (fst y)) (snd y))
          where
          from-next-lift : fiber (fst iN) (fst kC (fst y))
            → fiber (fst next-page) (H.cycle-class y)
          from-next-lift (w , pw) = next-cycle ,
            cong H.cycle-class (H.Cycles.cycle-path
              (cong (fst f) (Z.path s c (suc k) refl) ∙ pz))
            where
            lifted = fst (LinearIso.backward coordinate) (fst Native.IN.factor w)
            lifted-value : fst (k-inclusion (suc s) a k) lifted
              ≡ fst (root-k (suc s) a k) (fst z)
            lifted-value = cong (λ v → fst ki (fst v))
                (LinearIso.section coordinate (fst Native.IN.factor w))
              ∙ cong (fst ki) (pw ∙ sym (cong (fst kC) pz))
              ∙ Presentation.k-value old z

            next-cycle : Z.Carrier (suc s) a k
            next-cycle = fst z , PT.∣ lifted , lifted-value ∣₁

    next-boundary-zero : ∀ b → fst next-page (fst (boundary (suc s) a k) b)
      ≡ LeftModuleStr.0m (snd (S.E (suc s) a k))
    next-boundary-zero b = PT.rec (SQ.squash/ _ _) from-boundary
      (ExactAt.preimage (S.k-i s a (suc (suc k)))
        (fst co (fst b)) (cong fst (snd b)))
      where
      from-boundary : fiber (fst kL) (fst co (fst b))
        → fst next-page (fst (boundary (suc s) a k) b)
          ≡ LeftModuleStr.0m (snd (S.E (suc s) a k))
      from-boundary (y , py) = sym (SQ.eq/ H.Cycles.cycle-zero
        (fst to-cycle (fst (boundary (suc s) a k) b))
        (y , H.Cycles.cycle-path (EC.+IdR (fst Native.up y) ∙ value)))
        where
        value : fst Native.up y ≡ fst forget-value (fst (boundary (suc s) a k) b)
        value = cong (fst j) py ∙ sym (Presentation.j-value old (fst b))
          ∙ cong (fst f) (Z.path s c (suc k) refl)

    next-kernel : (x : Z.Carrier (suc s) a k)
      → fst next-page x ≡ LeftModuleStr.0m (snd (S.E (suc s) a k))
      → PT.∥ fiber (fst (boundary (suc s) a k)) x ∥₁
    next-kernel x vanishes = PT.rec PT.isPropPropTrunc from-boundary
      (Boundary.equality→boundary H.boundary-complex
        H.Cycles.cycle-zero (fst to-cycle x) (sym vanishes))
      where
      from-boundary : H.Quotient.BoundaryRelated H.Cycles.cycle-zero (fst to-cycle x)
        → PT.∥ fiber (fst (boundary (suc s) a k)) x ∥₁
      from-boundary (y , py) = PT.rec PT.isPropPropTrunc from-cover
        (j-cover-onto s c (suc k) (fst kL y))
        where
        d-value : fst Native.up y ≡ fst forget-value x
        d-value = sym (EC.+IdR (fst Native.up y)) ∙ cong fst py

        from-cover : fiber (fst co) (fst kL y)
          → PT.∥ fiber (fst (boundary (suc s) a k)) x ∥₁
        from-cover (v , pv) = PT.map combine
          (ExactAt.preimage (Presentation.exact old) difference difference-zero)
          where
          j-value : fst f (fst (j-cycle s c (suc k)) v) ≡ fst forget-value x
          j-value = Presentation.j-value old v ∙ cong (fst j) pv ∙ d-value

          difference : Z.Carrier s c (suc k)
          difference = Z.add s c (suc k) (fst (forget s a k) x)
            (Z.neg s c (suc k) (fst (j-cycle s c (suc k)) v))

          difference-zero : fst f difference ≡ EC.0m
          difference-zero = f.pres+ (fst (forget s a k) x)
              (Z.neg s c (suc k) (fst (j-cycle s c (suc k)) v))
            ∙ cong (EC._+_ (fst forget-value x))
                (f.pres- (fst (j-cycle s c (suc k)) v) ∙ cong EC.-_ j-value)
            ∙ EC.+InvR (fst forget-value x)

          combine : fiber (fst (boundary s c (suc k))) difference
            → fiber (fst (boundary (suc s) a k)) x
          combine (b , pb) = (RawD._+_ v (fst b) , cover-zero) , Z.path (suc s) a k
            (raw-j.pres+ v (fst b)
              ∙ cong (RawE._+_ (fst (root-j s c (suc k)) v)) (cong fst pb)
              ∙ RawE.+Comm (fst (root-j s c (suc k)) v)
                  (RawE._+_ (fst x) (RawE.- (fst (root-j s c (suc k)) v)))
              ∙ subtract-reassemble (Middle s c (suc k)) (fst x)
                  (fst (root-j s c (suc k)) v))
            where
            cover-zero : fst (j-cover (suc s) a k) (RawD._+_ v (fst b))
              ≡ LeftModuleStr.0m (snd (S.D (suc s) a (suc k)))
            cover-zero = Native.I.path (cong (fst iL)
              (co.pres+ v (fst b) ∙ cong₂ DC._+_ pv (snd b) ∙ DC.+IdR (fst kL y))
              ∙ ExactAt.zero (S.k-i s a (suc (suc k))) y)

    next : Presentation (suc s) a k
    next .Presentation.page = next-page
    next .Presentation.j-value = next-j-value
    next .Presentation.k-value = next-k-value
    next .Presentation.onto = next-onto
    next .Presentation.exact .ExactAt.zero = next-boundary-zero
    next .Presentation.exact .ExactAt.preimage = next-kernel

  all-pages : (s a k : ℕ) → Presentation s a k
  all-pages zero = initial
  all-pages (suc s) = Step.next s (all-pages s)
