module Hopf.SecondaryExistence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; +-suc; +-comm; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; no; yes)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM+1→EM)
import Hopf.Algebra as A
import Hopf.CycleModule as C
import Hopf.PrimaryFiber as S
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus; act-add; act-mul; act-pull)
import Hopf.FiberNullExtension as G

private
  align : ∀ m d w → (m + w) + d ≡ m + (d + w)
  align m d w = sym (+-assoc m w d) ∙ cong (m +_) (+-comm w d)

  fold-related : ∀ {U V : Type} (R : U → V → Type) add plus
    → (∀ u u′ v v′ → R u v → R u′ v′ → R (add u u′) (plus v v′))
    → ∀ j (u : (l : ℕ) → l ≤ j → U) (v : (l : ℕ) → l ≤ j → V)
    → (∀ l h → R (u l h) (v l h)) → R (A.fold≤ j add u) (A.fold≤ j plus v)
  fold-related R add plus step zero u v agrees = agrees 0 ≤-refl
  fold-related R add plus step (suc j) u v agrees = step _ _ _ _
    (fold-related R add plus step j _ _ (λ l h → agrees l (≤-suc h))) (agrees (suc j) ≤-refl)

module Coefficients (j m : ℕ) where
  private
    B = S.B j m
    X = S.K m
    a = S.primary j m

  -- The two casts are the degree of a composite and the homogeneous
  -- coordinate's *actual* witness d + 2ˡ = q, also used by A.boundary.
  coord : ∀ l (h : l ≤ j) d {q} → d + A.pow2 l ≡ q → A.Op d → S.H (m + q) B
  coord l h d e b = subst (λ t → S.H (m + t) B) e
    (subst (λ n → S.H n B) (align m d w)
      (S.act (m + w) d b ST.∣ (λ (y : B) → y l h) ∣₂))
    where w = A.pow2 l

  term : ∀ q → A.L j q → ∀ l → l ≤ j → Dec (A.pow2 l ≤ q) → S.H (m + q) B
  term q v l h (no _) = zeroH (m + q)
  term q v l h (yes (d , e)) = coord l h d e (v l h d e)

  private
    coord-pull : ∀ l (h : l ≤ j) d {q} (e : d + A.pow2 l ≡ q) (b : A.Op d)
      → S.pull (m + q) a (coord l h d e b)
      ≡ S.rho m q (subst A.Op e (b A.*A A.Sq (A.pow2 l)))
    coord-pull l h d e b = J (λ q s → S.pull (m + q) a (coord l h d s b)
        ≡ S.rho m q (subst A.Op s (b A.*A A.Sq w))) base e
      where
      w = A.pow2 l
      deg = align m d w
      proj : S.H (m + w) B
      proj = ST.∣ (λ y → y l h) ∣₂
      u = S.act (m + w) d b proj
      base : S.pull (m + (d + w)) a (coord l h d refl b)
           ≡ S.rho m (d + w) (subst A.Op refl (b A.*A A.Sq w))
      base = cong (S.pull (m + (d + w)) a)
          (substRefl {B = λ t → S.H (m + t) B} {x = d + w} (subst (λ n → S.H n B) deg u))
        ∙ sym (substCommSlice (λ n → S.H n B) (λ n → S.H n X) (λ n → S.pull n a) deg u)
        ∙ cong (subst (λ n → S.H n X) deg) (sym (act-pull (m + w) d b a proj))
        ∙ sym (act-mul m d w b (A.Sq w) (S.ι m))
        ∙ cong (S.rho m (d + w)) (sym (substRefl {B = A.Op} (b A.*A A.Sq w)))

  total : ∀ q → A.L j q → S.H (m + q) B
  total q v = A.fold≤ j (plusH (m + q)) (λ l h → term q v l h (≤Dec (A.pow2 l) q))

  total-pull : ∀ q (v : A.L j q) → S.pull (m + q) a (total q v) ≡ S.rho m q (A.boundary {j} {q} v)
  total-pull q v = fold-related R (plusH n) A._+A_ step j (λ l h → term q v l h (≤Dec (A.pow2 l) q)) (C.boundaryCell {j} {q} v) (λ l h → cell l h (≤Dec (A.pow2 l) q))
    where
    n = m + q
    R : S.H n B → A.Op q → Type
    R u b = S.pull n a u ≡ S.rho m q b
    step : ∀ u u′ b b′ → R u b → R u′ b′ → R (plusH n u u′) (b A.+A b′)
    step u u′ b b′ p p′ = sym (pull-plus n a u u′) ∙ cong₂ (plusH n) p p′ ∙ sym (act-add m q b b′ (S.ι m))
    cell : ∀ l (h : l ≤ j) (test : Dec (A.pow2 l ≤ q))
         → R (term q v l h test) (C.boundaryTerm {j} {q} v l h test)
    cell l h (no _) = refl
    cell l h (yes (d , e)) = coord-pull l h d e (v l h d e)

βClass : ∀ j q m → A.L j q → S.H (m + q) (S.B j m)
βClass j q m = Coefficients.total j m q

cycle-null : ∀ j q m (c : A.Cycle j q)
  → S.pull (m + q) (S.primary j m) (βClass j q m (c .fst)) ≡ zeroH (m + q)
cycle-null j q m c = Coefficients.total-pull j m q (c .fst) ∙ cong (S.rho m q) (c .snd)

desusp : ∀ m q → 2 ≤ q → Ω (EM∙ ℤ/2 (m + q)) .fst → S.K (m + predℕ q)
desusp m zero lo _ = Empty.rec (¬-<-zero (≤-trans ≤-sucℕ lo))
desusp m (suc q) _ γ = ΩEM+1→EM {G = ℤ/2} (m + q)
  (subst (λ n → Ω (EM∙ ℤ/2 n) .fst) (+-suc m q) γ)

module CycleExtension (j q m : ℕ) (c : A.Cycle j q) (lo : 2 ≤ q) where
  private
    X B K : Pointed₀
    X = EM∙ ℤ/2 m
    B = S.B j m , S.b₀ j m
    K = EM∙ ℤ/2 (m + q)
    a : X →∙ B
    a = S.primary j m , S.primary₀ j m
    κ = βClass j q m (c .fst)
    t = m + predℕ q
    e = desusp m q lo

  looped : (B →∙ K) → S.H t (S.ΩB j m)
  looped β = ST.∣ (λ γ → e (Ω→ β .fst γ)) ∣₂

  -- Both witnesses live under one propositional truncation. No map out
  -- of the quotient of operations into an untruncated mapping type.
  Witness : Type
  Witness = Σ[ β ∈ (B →∙ K) ] ((ST.∣ β .fst ∣₂ ≡ κ) ×
              (Σ[ η ∈ S.H t (S.F j m) ] (S.restrict j m t η ≡ looped β)))

  cycle-extension : PT.∥ Witness ∥₁
  cycle-extension = PT.rec PT.squash₁ onRep (rep κ)
    where
    rep : ∀ {U : Type} (u : ST.∥ U ∥₂) → PT.∥ Σ[ z ∈ U ] (ST.∣ z ∣₂ ≡ u) ∥₁
    rep = ST.elim (λ _ → isProp→isSet PT.squash₁) (λ z → PT.∣ z , refl ∣₁)

    onRep : Σ[ f ∈ (B .fst → K .fst) ] (ST.∣ f ∣₂ ≡ κ) → PT.∥ Witness ∥₁
    onRep (f , represents) = PT.map fromNull (Iso.fun ST.PathIdTrunc₀Iso
      (cong (S.pull (m + q) (a .fst)) represents ∙ cycle-null j q m c))
      where
      fromNull : ((λ x → f (a .fst x)) ≡ (λ _ → K .snd)) → Witness
      fromNull h = β , represents , ST.∣ (λ z → e (E.extend (n .fst) z)) ∣₂ ,
        cong ST.∣_∣₂ (funExt λ γ → cong e (E.restrict-extend (n .fst) (n .snd) γ))
        where
        β : B →∙ K
        β = f , sym (cong f (a .snd)) ∙ funExt⁻ h (X .snd)
        module E = G.Extension X B K a β
        n = E.normalize (funExt⁻ h)

  -- Apply to barL once desuspension of the coefficient sum is identified.
  realize : (target : S.H t (S.ΩB j m))
    → (∀ β → ST.∣ β .fst ∣₂ ≡ κ → looped β ≡ target)
    → PT.∥ Σ[ η ∈ S.H t (S.F j m) ] (S.restrict j m t η ≡ target) ∥₁
  realize target identify = PT.map (λ { (β , represents , η , restricts) →
    η , restricts ∙ identify β represents }) cycle-extension
