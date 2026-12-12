{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedWindow where

-- A local derived-couple diagram. The nine positions need not be the
-- same module: this is the graded version of the ordinary diagram
-- chase, with genuine image modules and genuine homology quotients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.LinearMapDifference using (subtract-reassemble)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCouple
open import Hopf.StableRecognitionExactCoupleImage
open import Hopf.StableRecognitionFiniteComparison using (module Boundary)

record ExactDiagram {ℓ : Level} (R : Ring ℓ) : Type (ℓ-suc ℓ) where
  field
    U V W DL D DR DP DN DF : LeftModule R ℓ
    iL : LeftModuleHom D DL
    iR : LeftModuleHom DR D
    kL : LeftModuleHom U D
    j : LeftModuleHom D V
    k : LeftModuleHom V DN
    jN : LeftModuleHom DN W
    iN : LeftModuleHom DF DN
    iP : LeftModuleHom DN DP
    iR-j : ExactAt iR j
    j-k : ExactAt j k
    kL-iL : ExactAt kL iL
    iN-jN : ExactAt iN jN
    k-iP : ExactAt k iP

module Derived {ℓ : Level} {R : Ring ℓ} (C : ExactDiagram R) where
  open ExactDiagram C
  private
    module D = LeftModuleStr (snd D)
    module DL = LeftModuleStr (snd DL)
    module DN = LeftModuleStr (snd DN)
    module DP = LeftModuleStr (snd DP)
    module W = LeftModuleStr (snd W)
    module E = LeftModuleStr (snd V)
    module DLT = GroupTheory (LeftModule→Group DL)
    module iL = IsLeftModuleHom (snd iL)
    module j = IsLeftModuleHom (snd j)
    module k = IsLeftModuleHom (snd k)
    module jN = IsLeftModuleHom (snd jN)
  module I = Image iL
  module IR = Image iR
  module IN = Image iN
  module IP = Image iP

  up : LeftModuleHom U V
  up = compLeftModuleHom kL j

  down : LeftModuleHom V W
  down = compLeftModuleHom k jN

  window : Window {R = R}
  window .Window.upper = U
  window .Window.center = V
  window .Window.lower = W
  window .Window.up = up
  window .Window.down = down
  window .Window.consecutive-zero x =
    cong (fst jN) (ExactAt.zero j-k (fst kL x)) ∙ jN.pres0

  module H = Homology window

  j-cycle : LeftModuleHom D H.Cycles.H₁-module
  fst j-cycle x = fst j x , cong (fst jN) (ExactAt.zero j-k x) ∙ jN.pres0
  snd j-cycle .IsLeftModuleHom.pres0 = H.Cycles.cycle-path j.pres0
  snd j-cycle .IsLeftModuleHom.pres+ x y = H.Cycles.cycle-path (j.pres+ x y)
  snd j-cycle .IsLeftModuleHom.pres- x = H.Cycles.cycle-path (j.pres- x)
  snd j-cycle .IsLeftModuleHom.pres⋆ r x = H.Cycles.cycle-path (j.pres⋆ r x)

  j-class : LeftModuleHom D H.H-module
  j-class = compLeftModuleHom j-cycle H.Quotient.class-map

  E' : LeftModule R ℓ
  E' = H.H-module

  before : LeftModuleHom IR.image-module I.image-module
  before = compLeftModuleHom IR.inclusion I.factor

  after : LeftModuleHom IN.image-module IP.image-module
  after = compLeftModuleHom IN.inclusion IP.factor

  -- If ix=iy, exactness gives x-y=ka merely. Its j-image is the
  -- actual differential of a, so the two resulting homology classes
  -- agree. This is the constant-value proof consumed by PT.rec→Set.
  j-class-constant : ∀ x y → fst iL x ≡ fst iL y
    → fst j-class x ≡ fst j-class y
  j-class-constant x y same = PT.rec (LeftModuleStr.is-set (snd E') _ _) related
    (ExactAt.preimage kL-iL (D._+_ x (D.- y)) difference-zero)
    where
    difference-zero : fst iL (D._+_ x (D.- y)) ≡ DL.0m
    difference-zero = iL.pres+ x (D.- y)
      ∙ cong₂ DL._+_ same (iL.pres- y) ∙ DL.+InvR (fst iL y)

    related : fiber (fst kL) (D._+_ x (D.- y))
      → fst j-class x ≡ fst j-class y
    related (a , preimage) = sym (SQ.eq/ (fst j-cycle y) (fst j-cycle x)
      (a , H.Cycles.cycle-path boundary))
      where
      boundary : E._+_ (fst up a) (fst j y) ≡ fst j x
      boundary = cong (λ z → E._+_ (fst j z) (fst j y)) preimage
        ∙ cong (λ z → E._+_ z (fst j y))
            (j.pres+ x (D.- y) ∙ cong (E._+_ (fst j x)) (j.pres- y))
        ∙ subtract-reassemble V (fst j x) (fst j y)

  j' : LeftModuleHom I.image-module E'
  j' = I.descendHom j-class j-class-constant

  k-cycle : LeftModuleHom H.Cycles.H₁-module IN.image-module
  fst k-cycle (x , cycle) = fst k x , ExactAt.preimage iN-jN (fst k x) cycle
  snd k-cycle .IsLeftModuleHom.pres0 = IN.path k.pres0
  snd k-cycle .IsLeftModuleHom.pres+ x y = IN.path (k.pres+ (fst x) (fst y))
  snd k-cycle .IsLeftModuleHom.pres- x = IN.path (k.pres- (fst x))
  snd k-cycle .IsLeftModuleHom.pres⋆ r x = IN.path (k.pres⋆ r (fst x))

  k-respects-boundary : (x y : H.Cycles.H₁) → H.Quotient.BoundaryRelated x y
    → fst k-cycle x ≡ fst k-cycle y
  k-respects-boundary x y (a , relation) = IN.path
    (sym (DN.+IdL (fst k (fst x)))
      ∙ cong (λ z → DN._+_ z (fst k (fst x))) (sym (ExactAt.zero j-k (fst kL a)))
      ∙ sym (k.pres+ (fst up a) (fst x))
      ∙ cong (fst k) (cong fst relation))

  k' : LeftModuleHom E' IN.image-module
  fst k' = SQ.rec IN.is-set (fst k-cycle) k-respects-boundary
  snd k' .IsLeftModuleHom.pres0 = IsLeftModuleHom.pres0 (snd k-cycle)
  snd k' .IsLeftModuleHom.pres+ = SQ.elimProp2 (λ _ _ → IN.is-set _ _)
    (IsLeftModuleHom.pres+ (snd k-cycle))
  snd k' .IsLeftModuleHom.pres- = SQ.elimProp (λ _ → IN.is-set _ _)
    (IsLeftModuleHom.pres- (snd k-cycle))
  snd k' .IsLeftModuleHom.pres⋆ r = SQ.elimProp (λ _ → IN.is-set _ _)
    (IsLeftModuleHom.pres⋆ (snd k-cycle) r)

  j'-on-image : ∀ x → fst j' (fst I.factor x) ≡ fst j-class x
  j'-on-image x = refl

  k'-on-cycle : ∀ x → fst k' (H.cycle-class x) ≡ fst k-cycle x
  k'-on-cycle x = refl

  before-j-zero : ∀ x → fst j' (fst before x) ≡ LeftModuleStr.0m (snd E')
  before-j-zero = IR.elimProp (λ _ → LeftModuleStr.is-set (snd E') _ _)
    (λ x → cong H.cycle-class (H.Cycles.cycle-path (ExactAt.zero iR-j x)))

  j-k-zero : ∀ x → fst k' (fst j' x) ≡ IN.image-zero
  j-k-zero = I.elimProp (λ _ → IN.is-set _ _)
    (λ x → IN.path (ExactAt.zero j-k x))

  k-after-zero : ∀ x → fst after (fst k' x) ≡ IP.image-zero
  k-after-zero = SQ.elimProp (λ _ → IP.is-set _ _)
    (λ x → IP.path (ExactAt.zero k-iP (fst x)))

  before-j-preimage : ∀ x → fst j' x ≡ LeftModuleStr.0m (snd E')
    → PT.∥ fiber (fst before) x ∥₁
  before-j-preimage = I.elimProp (λ _ → isPropΠ (λ _ → PT.isPropPropTrunc)) on-image
    where
    on-image : ∀ x → fst j-class x ≡ LeftModuleStr.0m (snd E')
      → PT.∥ fiber (fst before) (fst I.factor x) ∥₁
    on-image x vanishes = PT.rec PT.isPropPropTrunc from-boundary
      (Boundary.equality→boundary H.boundary-complex
        H.Cycles.cycle-zero (fst j-cycle x) (sym vanishes))
      where
      from-boundary : H.Quotient.BoundaryRelated H.Cycles.cycle-zero (fst j-cycle x)
        → PT.∥ fiber (fst before) (fst I.factor x) ∥₁
      from-boundary (a , relation) = PT.map lift-i
        (ExactAt.preimage iR-j (D._+_ x (D.- (fst kL a))) j-difference-zero)
        where
        d-a : fst up a ≡ fst j x
        d-a = sym (E.+IdR (fst up a)) ∙ cong fst relation

        j-difference-zero : fst j (D._+_ x (D.- (fst kL a))) ≡ E.0m
        j-difference-zero = j.pres+ x (D.- (fst kL a))
          ∙ cong (E._+_ (fst j x))
              (j.pres- (fst kL a) ∙ cong E.-_ d-a)
          ∙ E.+InvR (fst j x)

        lift-i : fiber (fst iR) (D._+_ x (D.- (fst kL a)))
          → fiber (fst before) (fst I.factor x)
        lift-i (y , preimage) = fst IR.factor y , I.path
          (cong (fst iL) preimage ∙ iL.pres+ x (D.- (fst kL a))
            ∙ cong (DL._+_ (fst iL x))
                (iL.pres- (fst kL a) ∙ cong DL.-_ (ExactAt.zero kL-iL a) ∙ DLT.inv1g)
            ∙ DL.+IdR (fst iL x))

  j-k-preimage : ∀ x → fst k' x ≡ IN.image-zero
    → PT.∥ fiber (fst j') x ∥₁
  j-k-preimage = SQ.elimProp (λ _ → isPropΠ (λ _ → PT.isPropPropTrunc)) on-cycle
    where
    on-cycle : ∀ x → fst k-cycle x ≡ IN.image-zero
      → PT.∥ fiber (fst j') (H.cycle-class x) ∥₁
    on-cycle x vanishes = PT.map
      (λ { (a , preimage) → fst I.factor a ,
        cong H.cycle-class (H.Cycles.cycle-path preimage) })
      (ExactAt.preimage j-k (fst x) (cong fst vanishes))

  jN-on-image-zero : ∀ x → fst jN (fst x) ≡ W.0m
  jN-on-image-zero = IN.elimProp (λ _ → W.is-set _ _) (ExactAt.zero iN-jN)

  k-after-preimage : ∀ x → fst after x ≡ IP.image-zero
    → PT.∥ fiber (fst k') x ∥₁
  k-after-preimage x vanishes = PT.map
    (λ { (a , preimage) →
      H.cycle-class (a , cong (fst jN) preimage ∙ jN-on-image-zero x) , IN.path preimage })
    (ExactAt.preimage k-iP (fst x) (cong fst vanishes))

  before-j : ExactAt before j'
  before-j .ExactAt.zero = before-j-zero
  before-j .ExactAt.preimage = before-j-preimage

  j-k-derived : ExactAt j' k'
  j-k-derived .ExactAt.zero = j-k-zero
  j-k-derived .ExactAt.preimage = j-k-preimage

  k-after : ExactAt k' after
  k-after .ExactAt.zero = k-after-zero
  k-after .ExactAt.preimage = k-after-preimage
