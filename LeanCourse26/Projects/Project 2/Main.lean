import Mathlib


/-! ## Topic: Minty's Trick

description...

Student 1: Theodor Ulsemer
Student 2: Laura Nimmrich
-/

namespace Minty

open Filter Topology

/-!  ## 1. General Assumptions

We work with a real Banach space X and an operator
A mapping X into its continuous dual X*.
-/

variable (X : Type*)
  [NormedAddCommGroup X]
  [NormedSpace ℝ X]
  [CompleteSpace X]

variable (A : X → StrongDual ℝ X)


/-! ## 2. Definitions -/
/- This defines weak convergence of a sequence in X. -/
def WeaklyConverges (u : ℕ → X) (u₀ : X) : Prop :=
  ∀ φ : StrongDual ℝ X,
  Tendsto (fun n => φ (u n)) Filter.atTop (𝓝 (φ u₀))

/- This defines weak-star convergence of a sequence in X*. -/
def WeakStarConverges
    (f : ℕ → StrongDual ℝ X)
    (f₀ : StrongDual ℝ X) : Prop :=
  ∀ x : X,
    Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))

/- This defines a monotone operator. -/
def MonotoneOperator : Prop :=
  ∀ u v : X,
    0 ≤ (A u) (u - v) - (A v) (u - v)

/- This defines a hemicontinuous operator. -/
def HemicontinuousOperator : Prop :=
  ∀ u v w : X,
    Continuous (fun t : Set.Icc (0 : ℝ) 1 => A (u + (t : ℝ) • v) w)

/- This defines a maximally monotone operator. -/
def MaximalMonotone : Prop :=
  ∀ (u : X) (b : StrongDual ℝ X),
    (∀ v : X,
      0 ≤ b (u - v) - (A v) (u - v)) →
    A u = b

/- This defines an operator of type M. -/
def TypeM : Prop :=
  ∀ (u : ℕ → X) (u₀ : X) (b : StrongDual ℝ X),
   (WeaklyConverges X u u₀ →
    WeakStarConverges X (fun n => A (u n)) b →
    Filter.limsup (fun n => (A (u n)) (u n)) Filter.atTop ≤ b u₀) →
    A u₀ = b


/-! ## 3. Lemmas -/


/-! ## 4. Minty's Trick -/
theorem mintys_trick
  (mono: MonotoneOperator X A)
  (hemi: HemicontinuousOperator X A) :
  MaximalMonotone X A ∧ TypeM X A:= by
  constructor
  · intro u b hu
    ext w
    apply le_antisymm
    ·
      -- let v : X := u - t • w
      sorry
    · sorry
  · unfold TypeM
    intro u u₀ b hw
    unfold MonotoneOperator at mono
    sorry

end Minty

#min_imports
