module Hopf.LiftIndependence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; fiberProjIso)
open import Cubical.Data.Empty as Empty using ()
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.WedgeConnectivity using (module WedgeConnectivity)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.PrimaryFiber as S
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus)
open import Hopf.Dimensions using (pow2; pow2-positive)

-- The homotopy fiber here stores paths *to* the basepoint; hence this is
-- a right action and the difference of paths over one point is h⁻¹ · k.
module Action (j m : ℕ) where
  F = S.F j m
  ΩB = S.ΩB j m
  μ : F × ΩB → F
  μ ((x , h) , γ) = x , h ∙ γ

  unit : (a : F) → μ (a , refl) ≡ a
  unit (x , h) i = x , rUnit h (~ i)

  associative : (a : F) (γ δ : ΩB) → μ (a , γ ∙ δ) ≡ μ (μ (a , γ) , δ)
  associative (x , h) γ δ i = x , assoc h γ δ i

  orbit : (γ : ΩB) → μ (S.f₀ j m , γ) ≡ S.ell j m γ
  orbit γ = refl

  private
    over : (a b : F) → a .fst ≡ b .fst → Σ[ γ ∈ ΩB ] (μ (a , γ) ≡ b)
    over (x , h) (y , k) p = J (λ y _ → (k : S.primary j m y ≡ S.b₀ j m) →
      Σ[ γ ∈ ΩB ] (μ ((x , h) , γ) ≡ (y , k)))
      (λ k → (sym h ∙ k) , (λ i → x , (assoc h (sym h) k ∙ cong (_∙ k) (rCancel h) ∙ sym (lUnit k)) i)) p k

  difference : ∀ {X : Type} (g g′ : X → F) → S.pull m g (S.u j m) ≡ S.pull m g′ (S.u j m)
    → PT.∥ Σ[ γ ∈ (X → ΩB) ] ((λ x → μ (g x , γ x)) ≡ g′) ∥₁
  difference g g′ equal = PT.map (λ h → (λ x → over (g x) (g′ x) (funExt⁻ h x) .fst) ,
    funExt (λ x → over (g x) (g′ x) (funExt⁻ h x) .snd)) (Iso.fun ST.PathIdTrunc₀Iso equal)

pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
  → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
pull-comp n f g = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

private
  low : ∀ {A : Type} {n N} → n ≤ N → isConnected N A → isConnected n A
  low {A} {n} (k , e) h = isConnectedSubtr n k (subst (λ i → isConnected i A) (sym e) h)

  merely : ∀ {A : Type} → isConnected 1 A → PT.∥ A ∥₁
  merely c = Iso.inv Tr.propTruncTrunc1Iso (c .fst)

  Bnd : (ℕ → Type) → ℕ → Type
  Bnd P j = (l : ℕ) → l ≤ j → P l

  finiteConn : ∀ k j (P : ℕ → Type) → (∀ l → isConnected k (P l)) → isConnected k (Bnd P j)
  finiteConn k zero P h = isConnectedRetract k (λ f → f 0 ≤-refl) ins back (h 0)
    where
    ins : P 0 → Bnd P 0
    ins x zero _ = x
    ins x (suc l) b = Empty.rec (¬-<-zero b)
    back : ∀ f → ins (f 0 ≤-refl) ≡ f
    back f i zero b = f 0 (isProp≤ ≤-refl b i)
    back f i (suc l) b = Empty.rec {A = ins (f 0 ≤-refl) (suc l) b ≡ f (suc l) b} (¬-<-zero b) i
  finiteConn k (suc j) P h = isConnectedRetract k split pack back both
    where
    T = Bnd (λ l → P (suc l)) j
    split : Bnd P (suc j) → P 0 × T
    split f = f 0 zero-≤ , λ l b → f (suc l) (suc-≤-suc b)
    pack : P 0 × T → Bnd P (suc j)
    pack (x , t) zero _ = x
    pack (x , t) (suc l) b = t l (pred-≤-pred b)
    back : ∀ f → pack (split f) ≡ f
    back f i zero b = f 0 (isProp≤ zero-≤ b i)
    back f i (suc l) b = f (suc l) (isProp≤ (suc-≤-suc (pred-≤-pred b)) b i)
    both = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso k) (isOfHLevel× 0 (h 0) (finiteConn k j _ (λ l → h (suc l))))

const-zero : ∀ {X Y : Type} n → 1 ≤ n → (y : Y) (a : S.H n Y) → S.pull n (λ (_ : X) → y) a ≡ zeroH n
const-zero n pos y = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f → PT.rec (ST.squash₂ _ _)
  (λ p → cong ST.∣_∣₂ (funExt λ _ → p)) (merely (isConnectedPath 1 (low (suc-≤-suc pos) (isConnectedEM {G' = ℤ/2} n)) _ _))

module Evaluation (j m : ℕ) where
  open Action j m public
  private
    cb : isConnected (suc (suc m)) (S.B j m)
    cb = finiteConn _ j _ λ l → low (suc-≤-suc (subst (_≤ m + pow2 l)
      (+-suc m 0 ∙ cong suc (+-zero m)) (≤-+-≤ ≤-refl (pow2-positive l)))) (isConnectedEM {G' = ℤ/2} _)
    cΩ : isConnected (suc m) ΩB
    cΩ = isConnectedPath (suc m) cb _ _
    cF : isConnected (suc m) F
    cF = isConnectedFun→isConnected _ (isConnectedComp _ (S.p j m) _
      (isConnected→isConnectedFun _ (isConnectedEM {G' = ℤ/2} m))
      (λ x → isConnectedRetractFromIso _ (invIso (fiberProjIso _ _ x)) (isConnectedPath (suc m) cb _ _)))
    L : F → F × ΩB
    L a = a , refl
    R : ΩB → F × ΩB
    R γ = S.f₀ j m , γ

    -- Extend a homotopy, not a map: this includes the last degree 2m−1.
    axes : ∀ n → 2 ≤ n → suc n ≤ m + m → (a b : S.H n (F × ΩB))
      → S.pull n L a ≡ S.pull n L b → S.pull n R a ≡ S.pull n R b → a ≡ b
    axes n pos bound = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ2 λ _ _ → ST.squash₂ _ _)) onReps
      where
      onReps : (f g : F × ΩB → S.K n) → ST.∣ (λ a → f (L a)) ∣₂ ≡ ST.∣ (λ a → g (L a)) ∣₂
        → ST.∣ (λ a → f (R a)) ∣₂ ≡ ST.∣ (λ a → g (R a)) ∣₂ → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
      onReps f g p q = PT.rec2 (ST.squash₂ _ _) combine (Iso.fun ST.PathIdTrunc₀Iso p) (Iso.fun ST.PathIdTrunc₀Iso q)
        where
        P : F → ΩB → TypeOfHLevel ℓ-zero (m + m)
        P a γ = (f (a , γ) ≡ g (a , γ)) , subst (λ k → isOfHLevel k (f (a , γ) ≡ g (a , γ))) (bound .snd)
          (isOfHLevelPlus (bound .fst) (isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _))
        combine : _ → _ → _
        combine p q = PT.rec (ST.squash₂ _ _) (λ corner → cong ST.∣_∣₂ (funExt λ { (a , γ) →
          WedgeConnectivity.extension m m (F , S.f₀ j m) cF (ΩB , refl) cΩ P (funExt⁻ p) (funExt⁻ q) corner a γ }))
          (merely (isConnectedPath 1 (isConnectedPath 2 (low (suc-≤-suc pos) (isConnectedEM {G' = ℤ/2} n)) _ _) _ _))

  action-class : (d : ℕ) → 0 < d → d < m → (η : S.H (m + d) F)
    → S.pull (m + d) μ η ≡ plusH (m + d) (S.pull (m + d) fst η) (S.pull (m + d) snd (S.restrict j m (m + d) η))
  action-class d dp dm η = axes n (≤-+-≤ (≤-trans (≤-trans dp ≤-sucℕ) dm) dp)
    (subst (_≤ m + m) (+-suc m d) (≤-+ˡ {k = m} dm)) _ _ (left ∙ sym left′) (right ∙ sym right′)
    where
    n = m + d
    β = S.restrict j m n η
    pos : 1 ≤ n
    pos = ≤-trans dp ≤SumRight
    id-pull : ∀ {Y : Type} (a : S.H n Y) → S.pull n (λ x → x) a ≡ a
    id-pull = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)
    left = pull-comp n L μ η ∙ cong (λ f → S.pull n f η) (funExt unit) ∙ id-pull η
    right = pull-comp n R μ η
    left′ = sym (pull-plus n L (S.pull n fst η) (S.pull n snd β))
      ∙ cong₂ (plusH n) (pull-comp n L fst η ∙ id-pull η) (pull-comp n L snd β ∙ const-zero n pos refl β)
      ∙ E.rUnitₕ n {G = ℤ/2} η
    right′ = sym (pull-plus n R (S.pull n fst η) (S.pull n snd β))
      ∙ cong₂ (plusH n) (pull-comp n R fst η ∙ const-zero n pos (S.f₀ j m) η) (pull-comp n R snd β ∙ id-pull β)
      ∙ E.lUnitₕ n {G = ℤ/2} β

  change : ∀ {X : Type} d → 0 < d → d < m → (η : S.H (m + d) F) (g : X → F) (γ : X → ΩB)
    → S.pull (m + d) (λ x → μ (g x , γ x)) η ≡ plusH (m + d) (S.pull (m + d) g η) (S.pull (m + d) γ (S.restrict j m (m + d) η))
  change d dp dm η g γ = sym (pull-comp n pair μ η) ∙ cong (S.pull n pair) (action-class d dp dm η)
    ∙ sym (pull-plus n pair (S.pull n fst η) (S.pull n snd β))
    ∙ cong₂ (plusH n) (pull-comp n pair fst η) (pull-comp n pair snd β)
    where
    n = m + d
    β = S.restrict j m n η
    pair = λ x → g x , γ x

  same-values : ∀ {X : Type} d → 0 < d → d < m → (η : S.H (m + d) F)
    → (g g′ : X → F) → S.pull m g (S.u j m) ≡ S.pull m g′ (S.u j m)
    → ((γ : X → ΩB) → S.pull (m + d) γ (S.restrict j m (m + d) η) ≡ zeroH (m + d))
    → S.pull (m + d) g η ≡ S.pull (m + d) g′ η
  same-values d dp dm η g g′ same kill = PT.rec (ST.squash₂ _ _) (λ { (γ , p) → sym
    (cong (λ f → S.pull n f η) (sym p) ∙ change d dp dm η g γ ∙ cong (plusH n (S.pull n g η)) (kill γ)
     ∙ E.rUnitₕ n {G = ℤ/2} (S.pull n g η)) }) (difference g g′ same)
    where n = m + d
