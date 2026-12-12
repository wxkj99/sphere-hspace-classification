module Hopf.LowFiberRecognitionProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (Pointed₀; typ; pt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; discreteℕ; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.WedgeConnectivity using (module WedgeConnectivity)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
import Hopf.PrimaryFiber as F
import Hopf.ActionLaws as W
import Hopf.Algebra as A

weakenConn : ∀ {u v} {X : Type} → u ≤ v → isConnected v X → isConnected u X
weakenConn {u} {X = X} (d , p) c = isConnectedSubtr u d (subst (λ n → isConnected n X) (sym p) c)

raise : ∀ {u v} {X : Type} → u ≤ v → isOfHLevel u X → isOfHLevel v X
raise {X = X} (d , p) h = subst (λ n → isOfHLevel n X) p (isOfHLevelPlus d h)

module Split (m n : ℕ) (range : suc n ≤ m + m) (high : 2 ≤ n) where
  z = 0ₖ {G = ℤ/2} n
  plus = E._+ₖ_ {G = ℤ/2} {n = n}

  -- The equality family has h-level n+1; wedge connectivity therefore
  -- applies even at n=2m-1.  The axes meet over just one point.
  binary : (U V : Pointed₀) → isConnected (suc m) (typ U) → isConnected (suc m) (typ V)
    → (f : typ U × typ V → F.K n) → ST.∣ f ∣₂ ≡ W.plusH n
      ST.∣ (λ ab → f (ab .fst , pt V)) ∣₂ ST.∣ (λ ab → f (pt U , ab .snd)) ∣₂
  binary U V cu cv f = Tr.rec {n = 1} (ST.squash₂ _ _) axis (isConnectedPath 1 (weakenConn (≤-trans (≤-sucℕ {n = 2}) conn-bound) cn) _ _ .fst)
    where
    cn = isConnectedEM {G' = ℤ/2} n
    conn-bound : 3 ≤ suc n
    conn-bound = suc-≤-suc high
    T : typ U → typ V → Type
    T a b = f (a , b) ≡ plus (f (a , pt V)) (f (pt U , b))
    axis : f (pt U , pt V) ≡ z → _
    axis h = Tr.rec {n = 1} (ST.squash₂ _ _) glue (isConnectedPath 1 (isConnectedPath 2 (weakenConn conn-bound cn) _ _) _ _ .fst)
      where
      left : ∀ a → T a (pt V)
      left a = sym (E.rUnitₖ n (f (a , pt V))) ∙ cong (plus (f (a , pt V))) (sym h)
      right : ∀ b → T (pt U) b
      right b = sym (E.lUnitₖ n (f (pt U , b))) ∙ cong (λ t → plus t (f (pt U , b))) (sym h)
      glue : left (pt U) ≡ right (pt V) → _
      glue p = cong ST.∣_∣₂ (funExt λ ab → G.extension (ab .fst) (ab .snd))
        where
        module G = WedgeConnectivity m m U cu V cv (λ a b → T a b , raise range (isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) _ _)) left right p

  module Factors (D : ℕ → Pointed₀) (cd : ∀ l → isConnected (suc m) (typ (D l))) where
    T : ℕ → Pointed₀
    T zero = D 0
    T (suc j) = (typ (T j) × typ (D (suc j))) , pt (T j) , pt (D (suc j))

    connected : ∀ j → isConnected (suc m) (typ (T j))
    connected zero = cd 0
    connected (suc j) = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso (suc m)) (isOfHLevel× 0 (connected j) (cd (suc j)))

    module Evaluate {X : Type} (x : (l : ℕ) → X → typ (D l)) where
      tuple : ∀ j → X → typ (T j)
      tuple zero = x 0
      tuple (suc j) t = tuple j t , x (suc j) t

      Family = (l : ℕ) → F.H n (typ (D l))
      total : ∀ j → Family → F.H n X
      total j a = A.fold≤ j (W.plusH n) (λ l _ → F.pull n (x l) (a l))

      fold-cong : ∀ j {a b : Family} → (∀ l → l ≤ j → a l ≡ b l) → total j a ≡ total j b
      fold-cong zero p = cong (F.pull n (x 0)) (p 0 ≤-refl)
      fold-cong (suc j) p = cong₂ (W.plusH n) (fold-cong j (λ l h → p l (≤-suc h))) (cong (F.pull n (x _)) (p _ ≤-refl))

      decompose : ∀ j (f : typ (T j) → F.K n) → Σ[ a ∈ Family ] (ST.∣ (λ t → f (tuple j t)) ∣₂ ≡ total j a)
      decompose zero f = a , proof
        where
        a : Family
        a zero = ST.∣ f ∣₂
        a (suc l) = W.zeroH n
        proof : ST.∣ (λ t → f (tuple 0 t)) ∣₂ ≡ total 0 a
        proof = refl
      decompose (suc j) f = b , path
        where
        U = T j
        V = D (suc j)
        ih = decompose j (λ u → f (u , pt V))
        a = ih .fst
        v : F.H n (typ V)
        v = ST.∣ (λ t → f (pt U , t)) ∣₂
        b : Family
        b l with discreteℕ (suc j) l
        ... | no _ = a l
        ... | yes p = subst (λ i → F.H n (typ (D i))) p v
        old : ∀ l → l ≤ j → a l ≡ b l
        old l h with discreteℕ (suc j) l
        ... | no _ = refl
        ... | yes p = Empty.rec (<-irrefl (subst (_≤ j) (sym p) h))
        last : v ≡ b (suc j)
        last with discreteℕ (suc j) (suc j)
        ... | no np = Empty.rec (np refl)
        ... | yes p = sym (cong (λ s → subst (λ i → F.H n (typ (D i))) s v) (isSetℕ _ _ p refl) ∙ substRefl {B = λ i → F.H n (typ (D i))} v)
        path : ST.∣ (λ t → f (tuple (suc j) t)) ∣₂ ≡ total (suc j) b
        path = cong (F.pull n (tuple (suc j))) (binary U V (connected j) (cd (suc j)) f)
          ∙ cong₂ (W.plusH n) (ih .snd ∙ fold-cong j old) (cong (F.pull n (x (suc j))) last)
