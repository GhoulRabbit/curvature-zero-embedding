import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology

/-!
# Outer weights in the isometric embedding argument

A compact angular set gives a two-sided bound, not a limit, for the
angular factor. Hence the statements below do not assume convergence of
the angles. The variable indexing a scale can be any filter, including a
sequence or an admissible path approaching a radial face.
-/

namespace OuterWeights
variable {ι : Type*} {l : Filter ι} {r w : ι → ℝ} {d k : ℕ}

/-- Uniform comparability of a weight with a power of a positive radius. -/
def OrderAt (l : Filter ι) (r w : ι → ℝ) (d : ℕ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ x in l,
    a * r x ^ d ≤ w x ∧ w x ≤ b * r x ^ d

structure Radius (l : Filter ι) (r : ι → ℝ) : Prop where
  pos : ∀ᶠ x in l, 0 < r x
  zero : Tendsto r l (𝓝 0)

/-- At every lower degree the normalized weight tends to zero. -/
theorem OrderAt.below (hw : OrderAt l r w d) (hr : Radius l r) (hk : k < d) :
    Tendsto (fun x => w x / r x ^ k) l (𝓝 0) := by
  obtain ⟨a,b,ha,_,bounds⟩ := hw
  have ht : Tendsto (fun x => b * r x ^ (d-k)) l (𝓝 0) := by
    simpa only [zero_pow (show d-k ≠ 0 by omega), mul_zero] using
      (hr.zero.pow (d-k)).const_mul b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hr.pos,bounds] with x hx h
    exact div_nonneg (le_trans (by positivity : 0 ≤ a * r x ^ d) h.1) (by positivity)
  · filter_upwards [hr.pos,bounds] with x hx h
    rw [div_le_iff₀ (pow_pos hx k), mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le]
    exact h.2

/-- At every higher degree the normalized weight diverges. -/
theorem OrderAt.above (hw : OrderAt l r w d) (hr : Radius l r) (hk : d < k) :
    Tendsto (fun x => w x / r x ^ k) l atTop := by
  obtain ⟨a,b,ha,_,bounds⟩ := hw
  refine tendsto_atTop.2 ?_
  intro B
  have ht : Tendsto (fun x => B * r x ^ (k-d)) l (𝓝 0) := by
    simpa only [zero_pow (show k-d ≠ 0 by omega), mul_zero] using
      (hr.zero.pow (k-d)).const_mul B
  filter_upwards [hr.pos,bounds,ht.eventually (gt_mem_nhds ha)] with x hx h hB
  rw [le_div_iff₀ (pow_pos hx k)]
  have hn := mul_le_mul_of_nonneg_right hB.le (pow_nonneg hx.le d)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le] at hn
  exact hn.trans h.1

theorem OrderAt.not_lower [l.NeBot] (hw : OrderAt l r w d)
    (hr : Radius l r) (hk : k < d) : ¬ OrderAt l r w k := by
  rintro ⟨a,b,ha,_,bounds⟩
  obtain ⟨x,hx,h,hlt⟩ := (hr.pos.and (bounds.and
    ((hw.below hr hk).eventually (gt_mem_nhds ha)))).exists
  exact (not_lt.mpr ((le_div_iff₀ (pow_pos hx k)).mpr h.1)) hlt

theorem OrderAt.unique [l.NeBot] (hw : OrderAt l r w d)
    (hv : OrderAt l r w k) (hr : Radius l r) : d = k := by
  rcases lt_trichotomy d k with h|h|h
  · exact (hv.not_lower hr h hw).elim
  · exact h
  · exact (hw.not_lower hr h hv).elim


/-- Comparability is multiplicative without any angular limit. -/
theorem OrderAt.mul {v : ι → ℝ} (hw : OrderAt l r w d) (hv : OrderAt l r v k)
    (hr : Radius l r) : OrderAt l r (fun x => w x * v x) (d+k) := by
  obtain ⟨a,b,ha,hb,bw⟩ := hw
  obtain ⟨c,e,hc,he,bv⟩ := hv
  refine ⟨a*c,b*e,by positivity,by positivity,?_⟩
  filter_upwards [hr.pos,bw,bv] with x hx hw' hv'
  rw [pow_add, mul_mul_mul_comm a, mul_mul_mul_comm b]
  have hw0 : 0 ≤ w x := le_trans (by positivity : 0 ≤ a * r x ^ d) hw'.1
  have hv0 : 0 ≤ v x := le_trans (by positivity : 0 ≤ c * r x ^ k) hv'.1
  exact ⟨mul_le_mul hw'.1 hv'.1 (by positivity) hw0,
         mul_le_mul hw'.2 hv'.2 hv0 (by positivity)⟩

theorem OrderAt.power (l : Filter ι) (r : ι → ℝ) (d : ℕ) :
    OrderAt l r (fun x => r x ^ d) d := by
  exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun x => by simp⟩

/-- Both negative cases in the paper use the actual weight r^m η². -/
theorem negative_weight {η : ι → ℝ} (hr : Radius l r)
    (hη : OrderAt l r η 3) (m : ℕ) :
    OrderAt l r (fun x => r x ^ m * η x ^ 2) (m + 6) := by
  simpa only [pow_two] using
    ((OrderAt.power l r m).mul (hη.mul hη hr) hr)

theorem negative_quartic {η : ι → ℝ} (hr : Radius l r)
    (hη : OrderAt l r η 3) :
    OrderAt l r (fun x => r x ^ 6 * η x ^ 2) 12 :=
  negative_weight hr hη 6

theorem negative_quintic {η : ι → ℝ} (hr : Radius l r)
    (hη : OrderAt l r η 3) :
    OrderAt l r (fun x => r x ^ 8 * η x ^ 2) 14 :=
  negative_weight hr hη 8

theorem failure_at_ten {η : ι → ℝ} (hr : Radius l r)
    (hη : OrderAt l r η 3) :
    Tendsto (fun x => (r x ^ 6 * η x ^ 2) / r x ^ 10) l (𝓝 0) :=
  (negative_quartic hr hη).below hr (by decide : 10 < 12)

/-- Positive double root, with the cutoff taking any value in [0,M]. -/
theorem positive_double {ω θ : ι → ℝ} {M : ℝ} (hr : Radius l r)
    (hω : OrderAt l r ω 0) (hM : 0 ≤ M)
    (hθ : ∀ᶠ x in l, 0 ≤ θ x ∧ θ x ≤ M) :
    OrderAt l r (fun x => r x ^ 10 * (ω x ^ 2 * (ω x ^ 2 + θ x))) 10 := by
  have h2 : OrderAt l r (fun x => ω x ^ 2) 0 := by
    simpa only [pow_two] using (hω.mul hω hr)
  have hsum : OrderAt l r (fun x => ω x ^ 2 + θ x) 0 := by
    obtain ⟨a,b,ha,hb,bw⟩ := h2
    refine ⟨a,b+M,ha,by positivity,?_⟩
    filter_upwards [bw,hθ] with x hx ht
    simp only [pow_zero,mul_one] at hx ⊢
    exact ⟨hx.1.trans (le_add_of_nonneg_right ht.1),add_le_add hx.2 ht.2⟩
  exact (OrderAt.power l r 10).mul (h2.mul hsum hr) hr

/-- The amplitude relevant to the measure is r A / w. -/
theorem test_bounded {A : ι → ℝ} {C : ℝ}
    (hr : Radius l r) (hw : OrderAt l r w (k+1))
    (hC : 0 ≤ C) (hA : ∀ᶠ x in l, |A x| ≤ C * r x ^ k) :
    ∃ B : ℝ, ∀ᶠ x in l, |r x * A x / w x| ≤ B := by
  obtain ⟨a,b,ha,_,bw⟩ := hw
  refine ⟨C / a, ?_⟩
  filter_upwards [hr.pos,bw,hA] with x hx hxw hax
  have hp : 0 < w x := lt_of_lt_of_le (by positivity) hxw.1
  rw [abs_div, abs_mul, abs_of_pos hx, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ r x * (C * r x ^ k) := mul_le_mul_of_nonneg_left hax hx.le
    _ = C / a * (a * r x ^ (k+1)) := by rw [pow_succ]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hxw.1 (by positivity)

/-- Any amplitude with a nonvanishing lower-order part blows up in
the original measure. This tests the quotient, not just the weight. -/
theorem test_diverges {A : ι → ℝ} {c : ℝ}
    (hr : Radius l r) (hw : OrderAt l r w d) (hk : k+1 < d)
    (hc : 0 < c) (hA : ∀ᶠ x in l, c * r x ^ k ≤ |A x|) :
    Tendsto (fun x => |r x * A x / w x|) l atTop := by
  have ht := hw.below hr hk
  obtain ⟨a,b,ha,_,bw⟩ := hw
  refine tendsto_atTop.2 ?_
  intro B
  have hz : Tendsto (fun x => B * (w x / r x ^ (k+1))) l (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul B
  filter_upwards [hr.pos,bw,hA,hz.eventually (gt_mem_nhds hc)] with x hx hxw hax hb
  have hp : 0 < w x := lt_of_lt_of_le (by positivity) hxw.1
  rw [abs_div, abs_mul, abs_of_pos hx, abs_of_pos hp, le_div_iff₀ hp]
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hx (k+1))] at hb
  exact hb.le.trans (by rw [pow_succ, ← mul_assoc, mul_comm _ (r x)]
                        exact mul_le_mul_of_nonneg_left hax hx.le)

theorem old_test_fails {η A : ι → ℝ} {c : ℝ} (hr : Radius l r)
    (hη : OrderAt l r η 3) (hc : 0 < c)
    (hA : ∀ᶠ x in l, c * r x ^ 9 ≤ |A x|) :
    Tendsto (fun x => |r x * A x / (r x ^ 6 * η x ^ 2)|) l atTop :=
  test_diverges hr (negative_quartic hr hη) (by decide : 9+1 < 12) hc hA

theorem corrected_test {η A : ι → ℝ} {C : ℝ} (hr : Radius l r)
    (hη : OrderAt l r η 3) (hC : 0 ≤ C)
    (hA : ∀ᶠ x in l, |A x| ≤ C * r x ^ 11) :
    ∃ B : ℝ, ∀ᶠ x in l, |r x * A x / (r x ^ 6 * η x ^ 2)| ≤ B :=
  test_bounded hr (negative_quartic hr hη) hC hA

/-- An explicit nonempty radial model. This also rules out vacuous
applications of the asymptotic statements at the bottom filter. -/
noncomputable def ray (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

theorem ray_radius : Radius atTop ray := by
  refine ⟨Eventually.of_forall (fun n => ?_), tendsto_one_div_add_atTop_nhds_zero_nat⟩
  unfold ray
  positivity

theorem witness :
    ¬ OrderAt atTop ray (fun n => ray n ^ 6 * (ray n ^ 3) ^ 2) 10 ∧
    Tendsto (fun n => |ray n * ray n ^ 9 / (ray n ^ 6 * (ray n ^ 3) ^ 2)|)
        atTop atTop ∧
    ∀ n, ray n * ray n ^ 11 / (ray n ^ 6 * (ray n ^ 3) ^ 2) = 1 := by
  have hη := OrderAt.power atTop ray 3
  refine ⟨(negative_quartic ray_radius hη).not_lower ray_radius (by decide),
    old_test_fails (A := fun n => ray n ^ 9) ray_radius hη one_pos ?_, ?_⟩
  · exact Eventually.of_forall fun n => by simpa only [one_mul] using le_abs_self (ray n ^ 9)
  · intro n
    have hn : 0 < ray n := by unfold ray; positivity
    apply (div_eq_iff (by positivity : ray n ^ 6 * (ray n ^ 3) ^ 2 ≠ 0)).mpr
    ring

end OuterWeights
