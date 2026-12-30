{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Triple.Detection where

-- On the first loop axis every projection except β₁ vanishes.
-- In row a=h only (h,h,1) remains, so the test sees exactly Sqʰ D.
open import Topology
open import Hopf.Projective.Base using (O; σ; σ-pull; pull-compose; apply)
import Hopf.Triple.Extension as Ext
open import Sphere.Suspension using (susp)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Hopf.PrimaryFiber
open import Hopf.Dimensions using (pow2; pow2-positive)
import Hopf.Projective.Comparison as C
import Hopf.Projective.Detection as Test
open import Hopf.Triple.Degrees using (plain; up; focus; one; Large; two)
open import Hopf.Triple.Tables
open import Hopf.ModTwo using (All; module Linear)
open import Hopf.Adem
import Hopf.Triple.Rows as Rows

private
  module Axis (j m : ℕ) where
    open Rows.Coordinates j m
    ax = axis j m
    f : Susp (K m) → B j m
    f t = Ext.At.evaluation j m (suspFun ax t)

    first : pull (suc m) f (β 1) ≡ σ m (ι m)
    first with ≤Dec 2 (pow2 (suc j))
    ... | no ne = Empty.rec (ne (≤-+-≤ (pow2-positive j) (pow2-positive j)))
    ... | yes _ = cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid x i) → refl })

    away : ∀ c → 2 ≤ c → pull (c + m) f (β c) ≡ zeroH (c + m)
    away zero bad = Empty.rec (¬-<-zero bad)
    away 1 bad = Empty.rec (<-irrefl bad)
    away (suc (suc i)) p with ≤Dec (3 + i) (pow2 (suc j))
    ... | no _ = refl
    ... | yes b = cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid x i) → refl })

module At (k : ℕ) (w : C.At.Witness (2 + k)) where
  open Rows.At k
  module Tst = Test.At (2 + k) w
  module Comp = C.At (2 + k)

  r = plain 4
  ts = tail
  ps = (r , up 0) ∷ ts
  valid : ok (r , ps)
  valid = row-test .fst

  module Row = AtRow r ps valid
  z = Comp.D
  N = m + h

  private
    M = suc N
    open Axis j m

    opaque
      equal-level : level r ≡ h
      equal-level = inj-+m {m = h}
        (cong (level r +_) (sym (focus k)) ∙ Row.degree ∙ dyadic)

      leading : pull M f (term M (r , up 0)) ≡ σ N (sqClass m h (ι m))
      leading = cong (λ c → pull M f (componentH (c + m) M (β c))) (one k)
        ∙ component-natural (suc m) M f (β 1) ∙ cong (componentH (suc m) M) first
        ∙ suspend-square m h (≤-suc ≤SumLeft) (ι m)

      others : ∀ us → All (λ t → Large (t .snd)) us → pull M f (row M us) ≡ zeroH M
      others [] _ = refl
      others ((y , u) ∷ us) big = pull-add M f (term M (y , u)) (row M us)
        ∙ cong₂ (plus M) (component-natural (c + m) M f (β c)
          ∙ cong (componentH (c + m) M) (away c (two k u (big .fst)))
          ∙ entry-zero (c + m) M) (others us (big .snd)) ∙ zero-plus M
        where
        c : ℕ
        c = index u

      principal : pull M f (row M ps) ≡ σ N (sqClass m h (ι m))
      principal = pull-add M f (term M (r , up 0)) (row M ts)
        ∙ cong₂ (plus M) leading (others ts only-one) ∙ Linear.runit {Susp (K m)} M _

      evaluate : (η : H N X) → Realizes N ps η → Comp.applied h η ≡ sqClass m h z
      evaluate η bar = cong (apply m N z) at-axis ∙ on-class z
        where
        at-axis : pull N ax (restrict j m N η) ≡ sqClass m h (ι m)
        at-axis = isoFunInjective (susp (d + h) (O m)) _ _
          (σ-pull N ax (restrict j m N η) ∙ cong (pull M (suspFun ax)) bar
            ∙ pull-compose M E.evaluation (suspFun ax) (row M ps) ∙ principal)
        on-class : (y : H m C.X) → apply m N y (sqClass m h (ι m)) ≡ sqClass m h y
        on-class = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

    Detects : ℕ → Type
    Detects e = (η : H (m + e) X) → Realizes (m + e) ps η
      → ¬ (componentH (m + e) target (pull (m + e) (Comp.g w) η) ≡ zeroH target)

    opaque
      detects : Detects h
      detects η bar p = Tst.on η
        (λ v → Tst.nonzero (sym (evaluate η bar) ∙ v))
        (subst (λ n → componentH N n (pull N (Comp.g w) η) ≡ zeroH n)
          (cong (m +_) dyadic ∙ +-assoc m h h) p)

  opaque
    special : Detects (level r)
    special = subst Detects (sym equal-level) detects
