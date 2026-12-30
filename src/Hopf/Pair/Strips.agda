{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Pair.Strips where

open import Topology
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Function using (hasType)
open import Cubical.Functions.Fibration using (fiberCong)
open import Cubical.Functions.Embedding
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; sphereConnected)
import Cubical.HITs.Truncation as Tr
open import Connectivity using (lower-connectivity; pointed-level)
open import Hopf.Pair.Sphere

private variable X Y Z : Type₀

over : (f : X → Y) (P : Y → Type₀) → isOfHLevelFun 2 f
  → isOfHLevelFun 2 (λ (v : Σ X (λ x → P (f x))) → (f (fst v) , snd v) :> Σ Y P)
over {X} f P h (y , v) = isOfHLevelRetract {A = fiber g (y , v)} 2
  {B = Σ (fiber f y) (λ q → singlP (λ i → P (snd q (~ i))) v)}
  (λ { ((x , u) , p) → (x , cong fst p) , u , λ i → snd (p (~ i)) })
  (λ { ((x , q) , u , p) → (x , u) , λ i → q i , p (~ i) })
  (λ _ → refl) (isSetΣSndProp (h y) (λ _ → isPropSinglP))
  where
  g : Σ X (λ x → P (f x)) → Σ _ P
  g p = f (fst p) , snd p

Faithful : (X → Y) → Type₀
Faithful f = ∀ x y → isEmbedding (cong {x = x} {y = y} f)

faithful : (g : X → Y) → isOfHLevelFun 2 g → Faithful g
faithful g h x y = hasPropFibers→isEmbedding
  (λ p → subst isProp (sym (fiberCong g p)) (h _ _ _))

cancel : (f : X → Y) (g : Y → Z) → Faithful g
  → isEquiv (λ x → g (f x)) → isEmbedding f
cancel f g h e x y = isoToIsEquiv (iso (cong f)
  (λ p → invEq E (cong g p))
  (λ p → invEq (cong (cong g) , h (f x) (f y) _ p) (secEq E (cong g p))) (retEq E))
  where
  E = congEquiv {x = x} {y = y} ((λ z → g (f z)) , e)

thenF : (f : X → Y) (g : Y → Z) → Faithful f → Faithful g → Faithful (λ x → g (f x))
thenF f g h k x y = isEmbedding-∘ (k (f x) (f y)) (h x y)

eqF : (i : Iso X Y) → Faithful (Iso.fun i)
eqF i x y = isEquiv→isEmbedding (iso→isEmbedding i x y)

module Along (S : Pointed₀) {C : Type₀} (j : typ S → C) (n : ℕ) (conn : isConnectedFun n j) where
  X∙ : Pointed₀
  X∙ = C , j (pt S)

  cut : ∀ {T : Pointed₀} → X∙ →∙ T → S →∙ T
  cut f = (λ x → fst f (j x)) , snd f

  bound : (T : Pointed₀) → isOfHLevel (2 + n) (typ T) → Faithful (cut {T})
  bound T h = faithful cut (over (λ (f : C → typ T) x → f (j x)) (λ f → f (pt S) ≡ pt T)
    (isOfHLevelPrecomposeConnected 2 n (λ _ → typ T , h) j conn))

  combine : (P : C → C → Type₀) → (∀ x y → isOfHLevel (n + n) (P x y))
    → (L : ∀ a y → P (j a) y) (R : ∀ x b → P x (j b))
    → (∀ a b → L a (j b) ≡ R (j a) b) → ∀ x y → P x y
  combine P h L R agree x = fst (Iso.inv (elim.isIsoPrecompose j n Q conn)
    (λ a → L a , funExt (agree a)) x)
    where
    Q : C → TypeOfHLevel _ n
    Q x = _ , isOfHLevelPrecomposeConnected n n (λ y → P x y , h x y) j conn (R x)

module Cells (d : ℕ) (pos : 2 ≤ d) {C : Type} (j : S₊ d → C)
  (conn : isConnectedFun (d + d) j) where
  open Bottom d
  private b = d + d
  open Along S j b conn
  private
    three : N ≡ d + b
    three = +'≡+ d A ∙ cong (d +_) (+'≡+ d d)

    space : isConnected (suc d) C
    space = isConnectedFun→isConnected (suc d) (isConnectedFunCancel j (λ _ → tt) d
      (isConnectedFun≤ d b j ≤SumLeft conn) (isConnected→isConnectedFun (suc d) (sphereConnected d)))

    restrict : ∀ Z → isConnected (suc d) (typ Z) → Faithful (cut {Z →∙ K∙ N ∙})
    restrict Z c = bound _ (pointed-level d (suc b) c
      (subst (λ n → isOfHLevel (suc n) (K N))
        (cong suc three ∙ sym (+-suc d b)) (hLevelEM ℤ/2 N)))

    other : ∀ {Z} → D N Z X∙ → D N Z S
    other f = flip→∙∙ (cut (flip→∙∙ f))

    corner : D N X∙ X∙ → D N S S
    corner f = other (cut f)

    faithful-corner : Faithful corner
    faithful-corner = thenF cut other (restrict X∙ space)
      (thenF flip→∙∙ (λ f → flip→∙∙ (cut f)) (eqF flip→∙∙Iso)
        (thenF cut flip→∙∙ (restrict S (sphereConnected d)) (eqF flip→∙∙Iso)))

    -- The corner mapping space is K_d, so for d ≥ 2 the two paths agree up to truncation.
    match : ∀ {f g : D N S S} (u v : f ≡ g) → Tr.hLevelTrunc 1 (u ≡ v)
    match u v = fst (isConnectedPath 1 (isConnectedPath 2
      (isConnectedRetractFromIso 3 (invIso (equivToIso both))
        (lower-connectivity (suc-≤-suc pos) (isConnectedEM d))) _ _) u v)

    high : isOfHLevel (b + b) (K N)
    high = subst (λ n → isOfHLevel n (K N))
      (cong (fst pos +_) (cong (2 +_) three) ∙ +-assoc (fst pos) 2 (d + b)
       ∙ cong (_+ (d + b)) (snd pos) ∙ +-assoc d d b)
      (isOfHLevelPlus (fst pos) (hLevelEM ℤ/2 N))

  -- The corner gives uniqueness. The two strips give existence.
  unique : {U : Type} (view : Iso U (D N X∙ X∙)) (E : K d → U) (F : U)
    → (∀ z x y → at (Iso.fun view (E z)) (j x) (j y) ≡ at (fst both z) x y)
    → (∀ x y → at (Iso.fun view (E (0ₖ d))) x y ≡ 0ₖ N)
    → PT.∥ (∀ x y → at (Iso.fun view F) (j x) y ≡ 0ₖ N) ∥₁
    → PT.∥ (∀ x y → at (Iso.fun view F) x (j y) ≡ 0ₖ N) ∥₁
    → isContr (fiber E F)
  unique {U} view E F β zeroE = PT.rec2 isPropIsContr λ L R →
    joinNull (ext L) (ext R)
    where
    raw = Iso.fun view
    prop : isProp (fiber E F)
    prop = isEmbedding→hasPropFibers (cancel E (λ x → corner (raw x))
      (thenF raw corner (eqF view) faithful-corner)
      (subst isEquiv (sym (funExt λ z → ext (β z))) (snd both))) F

    joinNull : cut (raw F) ≡ const∙ S (X∙ →∙ K∙ N ∙)
      → other (raw F) ≡ const∙ X∙ (S →∙ K∙ N ∙) → isContr (fiber E F)
    joinNull p q = Tr.rec {n = 1} isPropIsContr
      (λ r → inhProp→isContr (0ₖ d , isoFunInjective view _ _
        (ext λ x y → zeroE x y ∙ sym (whole r x y))) prop)
      (match (cong other p) (cong cut q))
      where
      whole : cong other p ≡ cong cut q → ∀ x y → at (raw F) x y ≡ 0ₖ N
      whole h = combine (λ x y → at (raw F) x y ≡ 0ₖ N)
        (λ _ _ → isOfHLevelPath (b + b) high _ _)
        (λ a y i → at (p i) a y) (λ x b i → at (q i) x b)
        (λ a b i k → at (h i k) a b)
