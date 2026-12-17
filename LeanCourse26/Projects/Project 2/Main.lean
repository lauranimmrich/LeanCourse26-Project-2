import Mathlib
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Topology.GDelta.MetrizableSpace

/-! ## Topic: Minty's Trick

Student 1: Theodor Ulsemer
Student 2: Laura Nimmrich
-/

namespace Minty

open Filter Topology

#click_suggestions

/-!  ## 1. General Assumptions
We work with a real normed space X and an operator A mapping X into its continuous dual X*.-/
variable (X : Type*)
  [NormedAddCommGroup X]
  [NormedSpace ℝ X]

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

lemma limsup_nonneg_real (f : ℕ → ℝ) (h : ∀ n, 0 ≤ f n) : 0 ≤ Filter.limsup f atTop := by
  unfold Filter.limsup
  unfold limsSup
  --contradiction
  sorry


/-! ## 4. Minty's Trick -/
theorem mintys_trick
  (hemi: HemicontinuousOperator X A) :
  MaximalMonotone X A:= by
  intro u b hu
  ext w
  apply le_antisymm

  -- Introducing the variable v in form of a function, once with + and once with -.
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

  -- dividing by t
    have hdiv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (A (v t)) w ≤ b w :=
      fun t ht => le_of_mul_le_mul_left (hv t ht) ht.1

  -- proving the limit of (A (v t)) w as t tends to 0 is (A u) w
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

  -- restricting the limit to positive t
    have hlim' : Tendsto (fun t => (A (v t)) w) (𝓝[>] 0) (𝓝 ((A u) w)) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds hlim
    apply le_of_tendsto hlim'
    rw [Filter.eventually_iff_exists_mem]
    use Set.Ioc (0 : ℝ) 1
    constructor
    · apply Ioc_mem_nhdsGT; norm_num
    · exact hdiv

  -- The second part is almost identical to the first part, but with a plus sign in front of t.
  · let v : ℝ → X := fun t => u + t • w
    have hv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (- t) * (A (v t)) w ≤ (- t) * b w := by
      intro t ht
      have rfl : u - (u + t • w) = (- t) • w := by simp
      calc
        (- t) * (A (v t)) w = (- t) * (A (u + t • w)) w             := by simp [v]
                      _ = (A (u + t • w)) (u - (u + t • w))         := by simp
                      _ = (A (u + t • w)) (u - (u + t • w)) + 0     := by simp
                      _ ≤ (A (u + t • w)) (u - (u + t • w)) + (b (u - (u + t • w))
                          - (A (u + t • w)) (u - (u + t • w)))      := by
                        gcongr
                        apply hu
                      _ = b (u - (u + t • w))                       := by simp
                      _ = (- t) * b w                               := by simp
    have hdiv : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (A (v t)) w ≥ b w :=
      fun t ht => (mul_le_mul_left_of_neg (neg_neg_of_pos ht.1)).1 (hv t ht)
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


/-! ## 4. The M-Property -/
theorem mintys_trick'
  (mono: MonotoneOperator X A)
  (hemi: HemicontinuousOperator X A) :
  TypeM X A:= by
  unfold TypeM
  intro u u₀ b hw

  -- We first show that for all v in X, the inequality 0 ≤ b u₀ - (A v) u₀ - (b - (A v)) v holds.
  -- Afterwards we apply Minty's trick to conclude that A u₀ = b.
  have hmlimsup : ∀ v : X, 0 ≤ b u₀ - (A v) u₀ - (b - (A v)) v := by
    intro v
    unfold MonotoneOperator at mono

  -- Using the monotonicity of A
    have hm : ∀ n  : ℕ, 0 ≤ (A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v := by
      intro n
      calc
        0 ≤ (A (u n)) ((u n) - v) - (A v) ((u n) - v)                   := mono (u n) v
        _ = ((A (u n)) (u n) - (A (u n)) v) - ((A v) (u n) - (A v) v)   := by
          rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
        _ = (A (u n)) (u n) - (A v) (u n) - ((A (u n)) v - (A v) v)     := by ring
        _ = (A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v       := by
          rw [←sub_apply (A (u n)) (A v) v]

  -- The second and third terms converge
    have hlim_u: Tendsto (fun n => ((A v) (u n))) atTop (𝓝 ((A v) u₀)) := by
      unfold WeaklyConverges at hw
      exact hw.1 (A v)
    have hlim_A: Tendsto (fun n => ((A (u n) - A v) v)) atTop (𝓝 ((b - A v) v)) := by
      simp_rw [sub_eq_add_neg]
      apply Tendsto.add
      · unfold WeakStarConverges at hw
        exact hw.2.1 v
      · simp

  -- Now we can take the limsup of the inequality and use the fact that limsup is monotone.
    have hlimsup : limsup (fun n => ((A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v)) atTop
      ≤ ((b u₀) - (A v) u₀ - (b - (A v)) v) := by

  -- introducing f and g to split into the converging and non-converging parts
      let f : ℕ → ℝ := fun n => (A (u n)) (u n)
      let g : ℕ → ℝ := fun n => - (A v) (u n) - ((A (u n)) - (A v)) v
      have hfg : (fun n => ((A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v)) = f + g := by
        ext n
        dsimp [f, g]
        ring
      have hglim: limsup g atTop = - (A v) u₀ - (b - (A v)) v := by
        dsimp [g]
        apply Tendsto.limsup_eq
        apply Tendsto.sub
        · simp
          exact hlim_u
        · exact hlim_A
      calc
        limsup (fun n => ((A (u n)) (u n) - (A v) (u n) - ((A (u n)) - (A v)) v)) atTop
          = limsup (f + g) atTop                := by grind
        _ ≤ limsup f atTop + limsup g atTop     := by
          apply limsup_add_le

  -- The lemma limsupp_add_le requires bounds from above AND below for both f and g.
          · apply isBoundedUnder_of
            rw [show f = fun n ↦ (A (u n)) (u n) from rfl]
            have hm' : ∀ (n : ℕ), (A (u n)) (u n) ≥  (A v) (u n) + (A (u n) - A v) v := by grind
            have hglim' : Tendsto (- g) atTop (𝓝 ((A v) u₀ + (b - A v) v)) := by
              rw [show g = fun n ↦ -(A v) (u n) - (A (u n) - A v) v from rfl, Pi.neg_def]
              simp_rw [neg_sub, sub_neg_eq_add, add_comm]
              apply Tendsto.add
              · apply hlim_u
              · exact hlim_A
            have hgbound : ∃ c, ∀ n, c ≤ -g n := by
              obtain ⟨c, hc⟩ := hglim'.bddBelow_range
              exact ⟨c, fun n => hc ⟨n, rfl⟩⟩
            obtain ⟨c, hc⟩ := hgbound
            rw [show g = fun n ↦ -(A v) (u n) - (A (u n) - A v) v from rfl] at hc
            simp_rw [neg_sub', sub_neg_eq_add, neg_neg] at hc
            use c
            intro n
            simp
            grw [hm' n]
            exact hc n
          · apply isBoundedUnder_of
            rw [show f = fun n ↦ (A (u n)) (u n) from rfl]
            simp
            sorry
          · sorry
          · sorry
        _ ≤ b u₀ + limsup g atTop               := by dsimp [f]; grw [hw.2.2]
        _ = b u₀ - (A v) u₀ - (b - (A v)) v     := by rw [hglim]; ring
    grw [← hlimsup]
    exact limsup_nonneg_real (fun n ↦ (A (u n)) (u n) - (A v) (u n) - (A (u n) - A v) v) hm

  -- Now we can apply Minty's trick to conclude that A u₀ = b.
  simp_rw [sub_apply, sub_sub_sub_comm, ← map_sub] at hmlimsup
  exact mintys_trick X A hemi u₀ b hmlimsup

end Minty

#check limsup_add_le
#print limsup_add_le

#min_imports
