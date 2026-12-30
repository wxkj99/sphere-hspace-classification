{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Construction where

-- Move the endpoint of the path space 0 ≡ y around a loop to compute the translation term.
open import Hopf.Projective.Base
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1-hom; ΩEM+1→EM-gen-hom)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
open import Sphere.SuspCup using (SuspCupSquare-left)
open import Hopf.PrimaryFiber
open import Hopf.Lifting using (compare-axes)
open import Hopf.Squares using (componentH)
open import Hopf.Projective.Series
open import Hopf.Projective.LoopProduct
import Hopf.Projective.Action as A

Y = Susp RP
translate : RP → RP → RP
translate q x = E._+ₖ_ {G = ℤ/2} {1} x q

module Torsor {B : Type} (o : B) (ep : RP → o ≡ o)
    (law : ∀ x q → ep (translate q x) ≡ ep x ∙ ep q) where
  Z = Σ[ t ∈ B ] Susp (o ≡ t)
  ev : Z → B
  ev (t , north) = o
  ev (t , south) = t
  ev (t , merid p i) = p i

  at : Y → Z
  at u = o , suspFun ep u

  shift : RP → Y → Y
  shift q = suspFun (translate q)

  move-end : ∀ q (a : Y) → PathP (λ i → Susp (o ≡ ep q i))
    (suspFun ep a) (suspFun ep (shift q a))
  move-end q north i = north
  move-end q south i = south
  move-end q (merid x r) i = merid
    (_▷_ {A = λ k → o ≡ ep q k} (compPath-filler (ep x) (ep q)) (sym (law x q)) i) r

  motion : ∀ q a → at a ≡ at (shift q a)
  motion q a i = ep q i , move-end q a i

open Torsor (O 2) (Iso.fun (enc 1)) (EM→ΩEM+1-hom {G = ℤ/2} 1) public

module At (k : ℕ) where
  j = suc k
  h = pow2 j
  d = h + h
  m = suc d
  module Act = A.At j m
  open Act using (act)
  t = fst (tower j)
  v = fst (tower (suc j))

  Witness : Type
  Witness = ∀ y → primary j m (v y) ≡ include j m (δ h (t y) (t y))

  opaque
    exists : PT.∥ Witness ∥₁
    exists = compare-axes j m v (λ y → δ h (t y) (t y)) each
      where
      each : ∀ l → suc l < d → componentH m (suc l + m) (z (suc j))
        ≡ ST.∣ (λ y → fst (axis-part m l) (δ h (t y) (t y))) ∣₂
      each zero b = one k ∙ SqH-top (suc h) (z j)
      each (suc l) b = low j (suc (suc l)) (suc-≤-suc (suc-≤-suc zero-≤)) b

  private
    base = endpoint h (sym (snd (tower j)))

    r : Z → K (suc m)
    r (y , a) = δ h (t y) (t (ev (y , a)))

    end : ∀ (w : Witness) u → primary j m (v (ev u)) ≡ include j m (r u)
    end w (y , a) = w (ev (y , a)) ∙ cong (include j m) (SuspCupSquare-left ℤ/2Ring (suc h)
      (λ b → t (ev (y , b))) (snd (tower j)) a)

  coeff : RP → K h
  coeff q = dec h (cong t (Iso.fun (enc 1) q))

  coeff-shift : ∀ q → coeff q ≡ O h → ∀ a → coeff (translate q a) ≡ coeff a
  coeff-shift q p a = cong (dec h) (cong (cong t) (EM→ΩEM+1-hom 1 a q)
    ∙ cong-∙ t (Iso.fun (enc 1) a) (Iso.fun (enc 1) q))
    ∙ ΩEM+1→EM-gen-hom h _ _ _ ∙ cong (E._+ₖ_ {G = ℤ/2} {h} (coeff a)) p ∙ E.rUnitₖ h _

  correction : RP → Y → K m
  correction q a = pairing h (coeff q) (t (ev (at a)))

  module _ (w : Witness) where
    open Act.Section (λ u → v (ev u)) r (end w)

    g : Y → F j m
    g a = attach (at a) (base (t (ev (at a))))

    opaque
      coprod : ∀ q a → act (correction q a) (g a) ≡ g (shift q a)
      coprod q a = move (motion q a)
        (base (t (ev (at a)))) (base (t (ev (at (shift q a))))) (correction q a)
        (slide h (sym (snd (tower j))) (cong t (Iso.fun (enc 1) q)) (λ i → t (ev (motion q a i))))
