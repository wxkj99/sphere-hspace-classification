{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionPointedFiberAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
  using (lUnit; rUnit; rCancel; assoc; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)

-- Strict fibers are the actual fibers used by the finite Whitehead
-- transition maps.  This action retains the paths in the fiber; it is
-- not an action on a set of components chosen afterwards.
module At (A B : Type) (a₀ : A) (f : A → B) where
  A∙ B∙ F : Pointed₀
  A∙ = A , a₀
  B∙ = B , f a₀
  F = fiber∙ {A = A∙} {B = B∙} (f , refl)

  action : (F ×∙ Ω B∙) →∙ F
  fst action ((a , p) , q) = a , p ∙ q
  snd action i = a₀ , lUnit refl (~ i)

  include-left : F →∙ (F ×∙ Ω B∙)
  include-left = (λ x → x , refl) , refl

  include-right : Ω B∙ →∙ (F ×∙ Ω B∙)
  include-right = (λ p → pt F , p) , refl

  connect : Ω B∙ →∙ F
  connect = (λ p → a₀ , p) , refl

  opaque
    left-axis : action ∘∙ include-left ≡ id∙ F
    left-axis = ΣPathP (refl , sym (lUnit (snd action)))
      ∙ (λ i → (λ { (a , p) → a , rUnit p (~ i) }) ,
        (λ j → a₀ , rUnit refl (~ i ∧ ~ j)))

    right-axis : action ∘∙ include-right ≡ connect
    right-axis = ΣPathP (refl , sym (lUnit (snd action)))
      ∙ (λ i → (λ p → a₀ , lUnit p (~ i)) ,
        (λ j → a₀ , lUnit refl (~ i ∧ ~ j)))

  module Maps (D : Pointed₀) where
    -- The strict post map omits only the terminal concatenation with
    -- refl.  In particular the domain map's whole point path remains.
    post : (D →∙ A∙) → D →∙ B∙
    post (h , p) = (λ d → f (h d)) , cong f p

    constant : D →∙ B∙
    constant = (λ _ → f a₀) , refl

    forget : (D →∙ F) → D →∙ A∙
    forget (h , p) = (λ d → fst (h d)) , cong fst p

    -- This is an exact mapping-into-fiber Iso, including the square at
    -- D's basepoint.  No connectivity or mere filler is used here.
    nullhomotopyIso : Iso (D →∙ F) (fiber post constant)
    Iso.fun nullhomotopyIso (h , p) = forget (h , p) ,
      (λ i → (λ d → snd (h d) i) , (λ j → snd (p j) i))
    Iso.inv nullhomotopyIso ((h , p) , q) =
      (λ d → h d , (λ i → fst (q i) d)) ,
      (λ j → p j , (λ i → snd (q i) j))
    Iso.sec nullhomotopyIso z = refl
    Iso.ret nullhomotopyIso z = refl

    pair : (h : D →∙ F) (q : D →∙ Ω B∙) → D →∙ (F ×∙ Ω B∙)
    fst (pair h q) d = fst h d , fst q d
    snd (pair h q) = cong₂ _,_ (snd h) (snd q)

    module Difference (h : D →∙ A∙) (p q : post h ≡ constant) where
      left right : D →∙ F
      left = Iso.inv nullhomotopyIso (h , p)
      right = Iso.inv nullhomotopyIso (h , q)

      difference : D →∙ Ω B∙
      difference = Iso.fun (ΩfunExtIso D B∙) (sym p ∙ q)

      value : (d : typ D)
        → fst difference d ≡ sym (snd (fst left d)) ∙ snd (fst right d)
      value d = cong-∙ (λ v → fst v d) (sym p) q

      action-value : (d : typ D)
        → fst (action ∘∙ pair left difference) d ≡ fst right d
      action-value d = ΣPathP (refl ,
          cong (snd (fst left d) ∙_) (value d)
        ∙ assoc (snd (fst left d)) (sym (snd (fst left d))) (snd (fst right d))
        ∙ cong (_∙ snd (fst right d)) (rCancel (snd (fst left d)))
        ∙ sym (lUnit (snd (fst right d))))

      -- This equality will only be used after applying π.  For actual
      -- Whitehead long layers the required homogeneity is supplied by
      -- their specified equivalence to a loop space.
      action-equation : isHomogeneous F
        → action ∘∙ pair left difference ≡ right
      action-equation homogeneous = →∙Homogeneous≡ homogeneous
        (funExt action-value)
