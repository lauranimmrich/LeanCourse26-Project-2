import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.EReal.Inv
import Init
import Mathlib.Topology.Sion
import Mathlib.Analysis.Normed.Unbundled.SmoothingSeminorm

/-! ## Topic: Minty's Trick

description...

Student 1: Theodor Ulsemer
Student 2: Laura Nimmrich
-/

namespace Minty

open Filter Topology

#click_suggestions

/-!  ## 1. General Assumptions

We work with a real Banach space X and an operator
A mapping X into its continuous dual X*.
-/

variable (X : Type*)
  [NormedAddCommGroup X]
  [NormedSpace ℝ X]
  --[CompleteSpace X]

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
    Continuous (fun t : ℝ => A (u + t • v) w)

/- This defines a maximally monotone operator. -/
def MaximalMonotone : Prop :=
  ∀ (u : X) (b : StrongDual ℝ X),
    (∀ v : X,
      0 ≤ b (u - v) - (A v) (u - v)) →
    A u = b

/- This defines an operator of type M. -/
def TypeM : Prop :=
  ∀ (u : ℕ → X) (u₀ : X) (b : StrongDual ℝ X),
   (WeaklyConverges X u u₀ ∧ WeakStarConverges X (fun n => A (u n)) b ∧
    Filter.limsup (fun n => (A (u n)) (u n)) Filter.atTop ≤ b u₀) →
    A u₀ = b


/-! ## 3. Lemmas -/

/-! ## 4. Minty's Trick -/
theorem mintys_trick
  --(mono: MonotoneOperator X A)
  (hemi: HemicontinuousOperator X A) :
  MaximalMonotone X A:= by
  intro u b hu
  ext w
  apply le_antisymm
  · let v : ℝ → X := fun t => u - t • w
    have hv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, t * (A (v t)) w ≤ t * b w := by
      intro t ht
      have rfl : u - (u - t • w) = t • w := by simp
      calc
        t * (A (v t)) w = t * (A (u - t • w)) w                                       := by simp [v]
                      _ = (A (u - t • w)) (u - (u - t • w))                           := by simp
                      _ = (A (u - t • w)) (u - (u - t • w)) + 0                       := by simp
                      _ ≤ (A (u - t • w)) (u - (u - t • w))
                          + (b (u - (u - t • w)) - (A (u - t • w)) (u - (u - t • w))) := by
                        gcongr
                        apply hu
                      _ = b (u - (u - t • w))                                         := by simp
                      _ = t * b w                                                     := by simp
    have hdiv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (A (v t)) w ≤ b w := by
      intro t ht
      have hpos : 0 ≤ t := by linarith [ht.1]
      have hn : t ≠ 0 := by linarith [ht.1]
      have hdiv' : (t * (A (v t)) w) / t ≤ (t * b w) / t := by
        apply div_le_div_of_nonneg_right (hv t ht) hpos
      rw [mul_div_cancel_left₀ (A (v t) w) hn] at hdiv'
      rw [mul_div_cancel_left₀ (b w) hn] at hdiv'
      exact hdiv'
    have hlim : Tendsto (fun t => (A (v t)) w) (𝓝 0) (𝓝 ((A u) w)) := by
      have hcont : Continuous (fun t : ℝ => A (u - t • w) w) := by
        have hcont' : Continuous (fun t : ℝ => A (u + t • (-w)) w) := by
          apply hemi u (-w) w
        simp at hcont'
        simp_rw [← sub_eq_add_neg] at hcont'
        exact hcont'
      dsimp [v]
      apply Continuous.tendsto'
      exact hcont
      simp
    have hlim' : Tendsto (fun t => (A (v t)) w) (𝓝[>] 0) (𝓝 ((A u) w)) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds hlim
    apply le_of_tendsto hlim'
    rw [Filter.eventually_iff_exists_mem]
    use Set.Ioc (0 : ℝ) 1
    constructor
    · apply Ioc_mem_nhdsGT; norm_num
    · exact hdiv
  · let v : ℝ → X := fun t => u + t • w
    have hv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (- t) * (A (v t)) w ≤ (- t) * b w := by
      intro t ht
      have rfl : u - (u + t • w) = (- t) • w := by simp
      calc
        (- t) * (A (v t)) w = (- t) * (A (u + t • w)) w             := by simp [v]
                      _ = (A (u + t • w)) (u - (u + t • w))         := by simp
                      _ = (A (u + t • w)) (u - (u + t • w)) + 0     := by simp
                      _ ≤ (A (u + t • w)) (u - (u + t • w)) + (b (u - (u + t • w)) - (A (u + t • w)) (u - (u + t • w))) := by
                        gcongr
                        apply hu
                      _ = b (u - (u + t • w))                       := by simp
                      _ = (- t) * b w                               := by simp
    have hdiv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (A (v t)) w ≥ b w := by
      intro t ht
      have hpos : 0 ≤ t := by linarith [ht.1]
      have hn : t ≠ 0 := by linarith [ht.1]
      have hdiv' : ((- t) * (A (v t)) w) / t ≤ ((- t) * b w) / t := by
        apply div_le_div_of_nonneg_right (hv t ht) hpos
      rw [div_le_div_iff_of_pos_right, mul_le_mul_left_of_neg] at hdiv'
      exact hdiv'
      simp [ht.1]
      exact ht.1
    have hlim : Tendsto (fun t => (A (v t)) w) (𝓝 0) (𝓝 ((A u) w)) := by
      have hcont : Continuous (fun t : ℝ => A (u + t • w) w) := by
        apply hemi u w w
      dsimp [v]
      apply Continuous.tendsto'
      exact hcont
      simp
    have hlim' : Tendsto (fun t => (A (v t)) w) (𝓝[>] 0) (𝓝 ((A u) w)) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds hlim
    apply ge_of_tendsto hlim'
    rw [Filter.eventually_iff_exists_mem]
    use Set.Ioc (0 : ℝ) 1
    constructor
    · apply Ioc_mem_nhdsGT; norm_num
    · exact hdiv

theorem mintys_trick'
  (mono: MonotoneOperator X A)
  (hemi: HemicontinuousOperator X A) :
  TypeM X A:= by
  unfold TypeM
  intro u u₀ b hw
  ext v
  unfold MonotoneOperator at mono
  have hm : ∀ n : ℕ, 0 ≤ (A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v := by
    intro n
    calc
      0 ≤ (A (u n)) ((u n) - v) - (A v) ((u n) - v)                   := mono (u n) v
      _ = ((A (u n)) (u n) - (A (u n)) v) - ((A v) (u n) - (A v) v)   := by rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
      _ = (A (u n)) (u n) - (A v) (u n) - ((A (u n)) v - (A v) v)     := by ring
      _ = (A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v       := by rw [←sub_apply (A (u n)) (A v) v]
  have hlim_u: Tendsto (fun n => ((A v) (u n))) atTop (𝓝 ((A v) u₀)) := by
    unfold WeaklyConverges at hw
    exact hw.1 (A v)
  have hlim_A: Tendsto (fun n => ((A (u n) - A v) v)) atTop (𝓝 ((b - A v) v)) := by
    simp_rw [sub_eq_add_neg]
    apply Filter.Tendsto.add
    · unfold WeakStarConverges at hw
      exact hw.2.1 v
    · simp
  have hlimsup : limsup (fun n => - (A v) (u n) - ((A (u n)) - (A v)) v) atTop ≤ ((b u₀) - (A v) u₀ - (b - (A v)) v) := by
    have hilfe : limsup ((fun n => (A (u n)) (u n)) + (fun n => - (A v) (u n) - ((A (u n)) - (A v)) v)) atTop ≤ limsup (fun n => (A (u n)) (u n)) atTop + limsup (fun n => - (A v) (u n) - ((A (u n)) - (A v)) v) atTop := by
      -- apply limsup_add_le
      sorry
    sorry
  sorry

#check limsup_add_le

#check limsup
end Minty

#min_imports
