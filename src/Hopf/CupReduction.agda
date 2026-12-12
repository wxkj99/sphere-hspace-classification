{-# OPTIONS --safe #-}
module Hopf.CupReduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-suc; isSetℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.HopfInvariant.Base as HI
import Cubical.ZCohomology.Base as ZH
import Cubical.ZCohomology.GroupStructure as ZG
open import LW.CohBase using (H; SqH; cupH; SqH-top)
open import LW.StableOperation using (Sq∙)
open import Hopf.LocalSquares using (pointedSquare; pointedSquare-in-range)
open import Hopf.SquareStability using (sqClass)
import Hopf.Invariant as Hopf
open import Cubical.Data.Nat using (zero)
open import Cubical.Data.Int using (ℤ; pos; negsuc; isEven)
open import Cubical.Data.Bool using (false; true≢false)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.AbGroup.Base using (AbGroup→Group)
import Cubical.Cohomology.EilenbergMacLane.Base as C
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (-ₖConst-ℤ/2-gen; +ₖ≡id-ℤ/2)

open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat.Order using (_≤_; ≤-+-≤; ≤SumLeft)
import Cubical.HITs.Truncation as T
open import Cubical.HITs.Sn.Properties using (wedgeconFun)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as EG
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Hopf.IntegerModel using (integer-model)

private
  raise : ∀ {X : Type} {n m : ℕ} → n ≤ m → isOfHLevel n X → isOfHLevel m X
  raise (t , p) h = subst (λ j → isOfHLevel j _) p (isOfHLevelPlus t h)

  change : (n : ℕ) → ZH.coHomK n → EM ℤ/2 n
  change n x = inducedFun-EM {G' = ℤAbGroup} {H' = ℤ/2} (ℤ→Fin 1 , isHomℤ→Fin 1) n (integer-model n .fst x)

  -- On the two coordinate spheres the binary law is precisely the unit
  -- law. Wedge connectivity extends it over their product, then truncate.
  change-add : (k : ℕ) (x y : ZH.coHomK (2 + k)) → change (2 + k) (ZG._+ₖ_ {n = 2 + k} x y)
            ≡ EG._+ₖ_ {G = ℤ/2} {n = 2 + k} (change (2 + k) x) (change (2 + k) y)
  change-add k = T.elim2 (λ _ _ → isOfHLevelPath (2 + d) (hLevelEM _ d) _ _)
    (wedgeconFun (suc k) (suc k) (λ _ _ → raise {n = 2 + d} {m = d + d}
      (≤-+-≤ (≤SumLeft {n = 2} {k = k}) ≤-refl) (isOfHLevelPath (2 + d) (hLevelEM _ d) _ _))
      (λ y → cong (change d) (ZG.lUnitₖ d T.∣ y ∣ₕ) ∙ sym (EG.lUnitₖ d (change d T.∣ y ∣ₕ)))
      (λ x → cong (change d) (ZG.rUnitₖ d T.∣ x ∣ₕ) ∙ sym (EG.rUnitₖ d (change d T.∣ x ∣ₕ))) refl)
    where d = 2 + k

-- Common representative-level map for both cupping and reduction lemmas.
redK : (n : ℕ) → ZH.coHomK n → EM ℤ/2 n
redK = change

-- The unpointed class action of this project's *particular* pointed square
-- agrees at the top with the native mod-2 cup square, not just with an
-- unspecified quadratic operation. Use the same degree cast for any class.
cup-square₂ : {X : Type} (n : ℕ) → H n X → H (n + n) X
cup-square₂ {X} n x = subst (λ t → H t X) (+'≡+ n n) (cupH n n x x)

square-is-cup : {X : Type} (n : ℕ) (x : H n X) → sqClass n n x ≡ cup-square₂ n x
square-is-cup {X} n x = cong (apply (n + n)) (pointedSquare-in-range n n ≤-refl)
  ∙ sym (fromPathP {A = λ i → H (e i) X} moving)
  ∙ cong₂ (subst (λ t → H t X)) (isSetℕ _ _ e (+'≡+ n n)) (SqH-top n x)
  where
  apply : (t : ℕ) → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 t → H t X
  apply t f = ST.map (λ a z → f .fst (a z)) x
  e = +'≡+ n n ∙ +-comm n n
  moving : PathP (λ i → H (e i) X) (SqH n n ≤-refl x)
            (apply (n + n) (subst (λ t → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 t) e (Sq∙ n n ≤-refl)))
  moving i = apply (e i) (subst-filler (λ t → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 t) e (Sq∙ n n ≤-refl) i)

-- An odd integer, of either sign, acts as the identity on *any* mod-two
-- cohomology group. No cyclicity claim for that group is required.
F₂Group = λ (n : ℕ) (X : Type) → AbGroup→Group (C.coHomGr n ℤ/2 X)

-- This is definitionally the coefficient map used in Obstruction.reduce₂.
reduce : ∀ {X : Type} n → ZH.coHom n X → H n X
reduce n = ST.map (λ f x → change n (f x))

reduction-hom : (k : ℕ) (X : Type) → GroupHom (ZG.coHomGr (2 + k) X) (F₂Group (2 + k) X)
reduction-hom k X = reduce d , makeIsGroupHom (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
  (λ a b → cong ST.∣_∣₂ (funExt (λ z → change-add k (a z) (b z)))))
  where d = 2 + k

private
  neg-self : ∀ {X : Type} n (x : H n X) → C.-ₕ_ {n = n} {G = ℤ/2} x ≡ x
  neg-self n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ f → cong ST.∣_∣₂ (funExt λ z → -ₖConst-ℤ/2-gen n (f z)))

  pair-off : ∀ {X : Type} n (x y : H n X) →
    C._+ₕ_ {n = n} {G = ℤ/2} x (C._+ₕ_ {n = n} {G = ℤ/2} x y) ≡ y
  pair-off {X} n x y = C.assocₕ n x x y ∙ cong (λ w → C._+ₕ_ {n = n} {G = ℤ/2} w y) (same x) ∙ C.lUnitₕ n y
    where
    same : (w : H n X) → C._+ₕ_ {n = n} {G = ℤ/2} w w ≡ C.0ₕ n
    same = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt λ z → +ₖ≡id-ℤ/2 n (f z)))

odd-scalar : ∀ {X : Type} n (x : H n X) (a : ℤ) → isEven a ≡ false → a ℤ[ F₂Group n X ]· x ≡ x
odd-scalar n x (pos zero) h = Empty.rec (true≢false h)
odd-scalar n x (pos (suc zero)) h = C.rUnitₕ n x
odd-scalar {X} n x (pos (suc (suc k))) h = pair-off n x (pos k ℤ[ F₂Group n X ]· x) ∙ odd-scalar n x (pos k) h
odd-scalar n x (negsuc zero) h = neg-self n x
odd-scalar n x (negsuc (suc zero)) h = Empty.rec (true≢false h)
odd-scalar {X} n x (negsuc (suc (suc k))) h = pair-off n (C.-ₕ_ {n = n} {G = ℤ/2} x) (negsuc k ℤ[ F₂Group n X ]· x) ∙ odd-scalar n x (negsuc k) h

-- On the integral side unpack the definition of H(f) as an identity of
-- actual cohomology classes (including its sign, not merely its parity).
module Cone (k : ℕ) (f : Hopf.AttachingMap k) where
  private
    X = HI.HopfInvariantPush k (fst f)
    top = 4 + (k + k)
    G = ZG.coHomGr top X
    β = HI.Hopfβ k f
    e = HI.Hopfβ-Iso k f
    h = Hopf.H k f

  integral-square : ZH.coHom top X
  integral-square = subst (λ n → ZH.coHom n X) (λ i → suc (suc (suc (+-suc k k i)))) (HI.⌣-α k f)

  oriented-square : integral-square ≡ h ℤ[ G ]· β
  oriented-square = isoFunInjective (fst e) integral-square (h ℤ[ G ]· β)
    (sym (Hopf.H-library k f) ∙ sym coordinate)
    where
    coordinate : Iso.fun (fst e) (h ℤ[ G ]· β) ≡ h
    coordinate = homPresℤ· {G = G} {H = ℤGroup} (Iso.fun (fst e) , snd e) β h
      ∙ cong (h ℤ[ ℤGroup ]·_) (HI.Hopfβ↦1 k f) ∙ rUnitℤ·ℤ h

  -- An additive map into mod-two cohomology forgets every odd scalar.
  odd-image : (red : GroupHom G (F₂Group top X)) → isEven h ≡ false
    → fst red integral-square ≡ fst red β
  odd-image red odd = cong (fst red) oriented-square
    ∙ homPresℤ· {G = G} {H = F₂Group top X} red β h
    ∙ odd-scalar top (fst red β) h odd

  reduce-odd-square : isEven h ≡ false → reduce top integral-square ≡ reduce top β
  reduce-odd-square = odd-image (reduction-hom (2 + (k + k)) X)

  -- Expose the *single* comparison still needed at the concrete cone.
  -- CupCompatibility has no parity assumption and mentions neither Sq nor H(f).
  private
    d = 2 + k
    top-index : d + d ≡ top
    top-index = cong (λ n → suc (suc n)) (+-suc k (suc k) ∙ cong suc (+-suc k k))
    in-square-degree = subst (λ n → H n X) (sym top-index)
    x = reduce d (HI.Hopfα k f)

  CupCompatibility : Type
  CupCompatibility = cup-square₂ d x ≡ in-square-degree (reduce top integral-square)

  odd-square-from-cup : CupCompatibility → isEven h ≡ false → sqClass d d x ≡ in-square-degree (reduce top β)
  odd-square-from-cup comparison odd = square-is-cup d x ∙ comparison ∙ cong in-square-degree (reduce-odd-square odd)
