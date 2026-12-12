{-# OPTIONS --cubical --safe #-}
{-
  The uniformized Cayley–Dickson multiplication.

  For a type B ("BU(1)") with an involution conj, put

      Q g h := join (g ≡ h) (conj g ≡ h)

  (unit linear isos ⋆ unit antilinear isos).  We define, uniformly in g h k,

      µ : Q g h → Q h k → Q g k

  On corners µ is path composition (plus conj and σ : g ≡ conj (conj g)).
  The glue/glue square is obtained from the single universal diamond family
  U over Susp Bool, after reducing p and q to refl by J.

  Hypotheses (module parameters), to be discharged for B = K(ℤ,2):
    e, e⁻, e-sec, eN, eS : a uniform parametrisation of loops by Susp Bool
    hc                   : σ ∙ conj p' ∙ p' ≡ refl  (conj acts by −1 on π₂)
-}
module Quaternion.Uniform where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.HITs.Join
open import Cubical.HITs.Susp
open import Cubical.Data.Bool

open import Quaternion.Diamond

module CD {ℓ} (B : Type ℓ)
  (conj  : B → B)
  (σ     : (g : B) → g ≡ conj (conj g))
  (e     : (g : B) → Susp Bool → g ≡ g)
  (e⁻    : (g : B) → g ≡ g → Susp Bool)
  (e-sec : (g : B) (ω : g ≡ g) → e g (e⁻ g ω) ≡ ω)
  (eN    : (g : B) → e g north ≡ refl)
  (eS    : (g : B) → e g south ≡ refl)
  (hc    : (g : B) (p' : conj g ≡ g) → σ g ∙ cong conj p' ∙ p' ≡ refl)
  where

  Q : B → B → Type ℓ
  Q g h = join (g ≡ h) (conj g ≡ h)

  one : {g : B} → Q g g
  one = inl refl

  ------------------------------------------------------------------
  -- the glue/glue filler, J-free:  a U-image moved along corner paths

  private
    -- p ∙ (p⁻¹ ∙ q) ≡ q
    alg' : ∀ {ℓ'} {A : Type ℓ'} {c d e' : A} (p : c ≡ d) (q : c ≡ e')
         → p ∙ (sym p ∙ q) ≡ q
    alg' p q = assoc p (sym p) q ∙ cong (_∙ q) (rCancel p) ∙ sym (lUnit q)

  -- any diamond in (X ≡ k) ⋆ (Y ≡ k) whose two corner ratios agree:
  -- the U-image  mapD (sf a) (sh b) (U (sx₀ a a'))  moved along corner paths
  sx₀ : {X k : B} (a a' : X ≡ k) → Susp Bool
  sx₀ {k = k} a a' = e⁻ k (sym a ∙ a')

  sf : {X k : B} (a : X ≡ k) → Susp Bool → X ≡ k
  sf {k = k} a y = a ∙ e k y

  sh : {Y k : B} (b : Y ≡ k) → Susp Bool → Y ≡ k
  sh {k = k} b y = b ∙ sym (e k y)

  sα : {X k : B} (a : X ≡ k) → sf a south ≡ a
  sα {k = k} a = cong (a ∙_) (eS k) ∙ sym (rUnit a)

  sα' : {X k : B} (a a' : X ≡ k) → sf a (sx₀ a a') ≡ a'
  sα' {k = k} a a' = cong (a ∙_) (e-sec k (sym a ∙ a')) ∙ alg' a a'

  sβ : {Y k : B} (b : Y ≡ k) → sh b north ≡ b
  sβ {k = k} b = cong (λ z → b ∙ sym z) (eN k) ∙ sym (rUnit b)

  sβ' : {X Y k : B} (a a' : X ≡ k) (b b' : Y ≡ k) → sym a ∙ a' ≡ sym b' ∙ b
      → sh b (sx₀ a a') ≡ b'
  sβ' {k = k} a a' b b' K = cong (λ z → b ∙ sym z) (e-sec k (sym a ∙ a') ∙ K)
                          ∙ cong (b ∙_) (symDistr (sym b') b) ∙ alg' b b'

  sE : {X Y k : B} (a a' : X ≡ k) (b : Y ≡ k)
     → Diamond (sf a south) (sf a (sx₀ a a')) (sh b north) (sh b (sx₀ a a'))
  sE a a' b = mapD (sf a) (sh b) (U (sx₀ a a'))

  solve : {X Y k : B} (a a' : X ≡ k) (b b' : Y ≡ k) → sym a ∙ a' ≡ sym b' ∙ b → Diamond a a' b b'
  solve a a' b b' K = moveD (sα a) (sα' a a') (sβ b) (sβ' a a' b b' K) (sE a a' b)

  -- σ ∙ conj p' ≡ p'⁻¹
  hc' : (g : B) (p' : conj g ≡ g) → σ g ∙ cong conj p' ≡ sym p'
  hc' g p' = rUnit _
           ∙ cong ((σ g ∙ cong conj p') ∙_) (sym (rCancel p'))
           ∙ assoc (σ g ∙ cong conj p') p' (sym p')
           ∙ cong (_∙ sym p') (sym (assoc (σ g) (cong conj p') p') ∙ hc g p')
           ∙ sym (lUnit (sym p'))

  private
    Kbase : (g : B) (p' : conj g ≡ g) {k : B} (q' : conj g ≡ k)
          → sym (refl ∙ refl) ∙ (σ g ∙ cong conj p' ∙ q') ≡ sym (p' ∙ refl) ∙ (refl ∙ q')
    Kbase g p' q' =
         cong (_∙ (σ g ∙ cong conj p' ∙ q')) (cong sym (sym (rUnit refl)))
      ∙∙ sym (lUnit _) ∙ assoc (σ g) (cong conj p') q' ∙ cong (_∙ q') (hc' g p')
      ∙∙ sym (cong₂ _∙_ (cong sym (sym (rUnit p'))) (sym (lUnit q')))

  Kfill : (g h k : B) (p : g ≡ h) (p' : conj g ≡ h) (q : h ≡ k) (q' : conj h ≡ k)
        → sym (p ∙ q) ∙ (σ g ∙ cong conj p' ∙ q') ≡ sym (p' ∙ q) ∙ (cong conj p ∙ q')
  Kfill g h k p p' q q' =
    J (λ h p → (p' : conj g ≡ h) {k : B} (q : h ≡ k) (q' : conj h ≡ k)
             → sym (p ∙ q) ∙ (σ g ∙ cong conj p' ∙ q') ≡ sym (p' ∙ q) ∙ (cong conj p ∙ q'))
      (λ p' q q' →
        J (λ k q → (q' : conj g ≡ k)
                 → sym (refl ∙ q) ∙ (σ g ∙ cong conj p' ∙ q') ≡ sym (p' ∙ q) ∙ (refl ∙ q'))
          (Kbase g p') q q')
      p p' q q'

  dfill : (g h k : B) (p : g ≡ h) (p' : conj g ≡ h) (q : h ≡ k) (q' : conj h ≡ k)
        → Diamond (p ∙ q) (σ g ∙ cong conj p' ∙ q') (cong conj p ∙ q') (p' ∙ q)
  dfill g h k p p' q q' =
    solve (p ∙ q) (σ g ∙ cong conj p' ∙ q') (cong conj p ∙ q') (p' ∙ q) (Kfill g h k p p' q q')

  ------------------------------------------------------------------
  -- the multiplication

  µ : {g h k : B} → Q g h → Q h k → Q g k
  µ (inl p)  (inl q)  = inl (p ∙ q)
  µ (inl p)  (inr q') = inr (cong conj p ∙ q')
  µ (inl p)  (push q q' j) = push (p ∙ q) (cong conj p ∙ q') j
  µ {g} (inr p') (inl q)  = inr (p' ∙ q)
  µ {g} (inr p') (inr q') = inl (σ g ∙ cong conj p' ∙ q')
  µ {g} (inr p') (push q q' j) = push (σ g ∙ cong conj p' ∙ q') (p' ∙ q) (~ j)
  µ (push p p' i) (inl q)  = push (p ∙ q) (p' ∙ q) i
  µ {g} (push p p' i) (inr q') = push (σ g ∙ cong conj p' ∙ q') (cong conj p ∙ q') (~ i)
  µ {g} {h} {k} (push p p' i) (push q q' j) = dfill g h k p p' q q' i j

  ------------------------------------------------------------------
  -- unit laws (no diamond needed)

  µ-lUnit : {g h : B} (x : Q g h) → µ one x ≡ x
  µ-lUnit (inl q)  = cong inl (sym (lUnit q))
  µ-lUnit (inr q') = cong inr (sym (lUnit q'))
  µ-lUnit (push q q' j) t = push (lUnit q (~ t)) (lUnit q' (~ t)) j

  µ-rUnit : {g h : B} (x : Q g h) → µ x one ≡ x
  µ-rUnit (inl p)  = cong inl (sym (rUnit p))
  µ-rUnit (inr p') = cong inr (sym (rUnit p'))
  µ-rUnit (push p p' i) t = push (rUnit p (~ t)) (rUnit p' (~ t)) i

  ------------------------------------------------------------------
  -- associativity strata that are free by path induction:
  -- left/right/middle multiplication by a linear corner inl p is
  -- (up to the unit laws) transport along p.

  Assoc : {g h k l : B} → Q g h → Q h k → Q k l → Type ℓ
  Assoc x y z = µ (µ x y) z ≡ µ x (µ y z)
