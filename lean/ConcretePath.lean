import OuterWeights
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A concrete path in the correction

At w = z = 0, v = x³ and h = x⁷ one has e = x⁶, d₁ = r² and
Θ = φ(0) r². Write B = φ(0). We first verify the sign and cutoff
conditions. Then we use the resulting monomials in the test quotient.
-/

open Filter Topology

namespace OuterWeights.Path
noncomputable section
variable {ι : Type*} {l : Filter ι} {x : ι → ℝ}

def u (t : ℝ) := (1 + t^2) ^ ((12:ℝ)⁻¹)
def radius (t : ℝ) := t * u t
def weight (t : ℝ) := radius t ^ 6 * (t^6 * (1+t))
def cutoffSix (t : ℝ) := (t^7)^2 / (radius t)^12
def term (m : ℕ) (B t : ℝ) := -(t^3)*(B * radius t ^ 2)^m
def test (m : ℕ) (B t : ℝ) := radius t * term m B t / weight t

theorem u_bounds (t : ℝ) : 1 ≤ u t ∧ u t ≤ 1 + t^2 := by
  have ht : 1 ≤ 1 + t^2 := by nlinarith [sq_nonneg t]
  exact ⟨Real.one_le_rpow ht (by norm_num),
    (Real.rpow_le_rpow_of_exponent_le ht (show (12:ℝ)⁻¹ ≤ 1 by norm_num)).trans_eq
      (Real.rpow_one _)⟩

theorem radius_power (t : ℝ) : radius t ^ 12 = (t^3)^4 + (t^7)^2 := by
  have h : u t ^ 12 = 1 + t^2 := by
    simpa only [u,Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := (1+t^2)) (n:=12) (by positivity) (by decide))
  rw [radius,mul_pow,h]
  ring

theorem u_tendsto (hr : Radius l x) : Tendsto (fun i => u (x i)) l (𝓝 1) := by
  have h : Tendsto (fun i => (1:ℝ) + x i ^ 2) l (𝓝 1) := by
    simpa using (hr.zero.pow 2).const_add (1:ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => (u_bounds _).1)
    (Eventually.of_forall fun _ => (u_bounds _).2)

theorem cutoff_limit (hr : Radius l x) :
    Tendsto (fun i => cutoffSix (x i)) l (𝓝 0) := by
  have h : Tendsto (fun i => x i ^ 2 / (1 + x i ^ 2)) l (𝓝 0) := by
    simpa using (hr.zero.pow 2).div ((hr.zero.pow 2).const_add (1:ℝ)) (by norm_num)
  refine h.congr' ?_
  filter_upwards [hr.pos] with i hi
  dsimp [cutoffSix]
  rw [radius_power]
  have hn : (x i ^ 3) ^ 4 + (x i ^ 7) ^ 2 ≠ 0 := by positivity
  apply (div_eq_div_iff (by positivity) hn).mpr
  ring

/-- L represents √γ, and a is the sixth power of an angular threshold. -/
theorem admissible (hr : Radius l x) (L : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in l, L * (x i)^7 < (x i)^6 ∧ cutoffSix (x i) < a := by
  have h : Tendsto (fun i => L * x i) l (𝓝 0) := by
    simpa only [mul_zero] using hr.zero.const_mul L
  filter_upwards [hr.pos,h.eventually (gt_mem_nhds zero_lt_one),
      (cutoff_limit hr).eventually (gt_mem_nhds ha)] with i hi hL hc
  refine ⟨?_,hc⟩
  calc
    _ = L * x i * (x i)^6 := by ring
    _ < 1 * (x i)^6 := mul_lt_mul_of_pos_right hL (by positivity)
    _ = _ := one_mul _

theorem exact10 {t : ℝ} (ht : 0 < t) (B : ℝ) :
    t ^ 2 * test 3 B t = -(B^3) * u t / (1+t) := by
  have hu : 0 < u t := zero_lt_one.trans_le (u_bounds t).1
  unfold test term weight radius
  field_simp
  ring

theorem exact12 {t : ℝ} (ht : 0 < t) (B : ℝ) :
    test 4 B t = -(B^4) * u t ^ 3 / (1+t) := by
  have hu : 0 < u t := zero_lt_one.trans_le (u_bounds t).1
  unfold test term weight radius
  field_simp
  ring

theorem old_limit (hr : Radius l x) (B : ℝ) :
    Tendsto (fun i => x i ^ 2 * test 3 B (x i)) l (𝓝 (-(B^3))) := by
  have h : Tendsto (fun i => -(B^3) * u (x i) / (1+x i)) l (𝓝 (-(B^3))) := by
    simpa using ((u_tendsto hr).const_mul (-(B^3))).div (hr.zero.const_add 1) (by norm_num)
  exact h.congr' (hr.pos.mono fun _ ht => (exact10 ht B).symm)

theorem new_limit (hr : Radius l x) (B : ℝ) :
    Tendsto (fun i => test 4 B (x i)) l (𝓝 (-(B^4))) := by
  have h : Tendsto (fun i => -(B^4) * u (x i)^3 / (1+x i)) l (𝓝 (-(B^4))) := by
    simpa using (((u_tendsto hr).pow 3).const_mul (-(B^4))).div
      (hr.zero.const_add 1) (by norm_num)
  exact h.congr' (hr.pos.mono fun _ ht => (exact12 ht B).symm)

/-- Along the actual correction path the old test tends to minus infinity. -/
theorem old_diverges (hr : Radius l x) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun i => test 3 B (x i)) l atBot := by
  refine tendsto_atBot.2 ?_
  intro C
  have hz : Tendsto (fun i => C * x i ^ 2) l (𝓝 0) := by
    simpa using (hr.zero.pow 2).const_mul C
  have hp : 0 < B^3 := by positivity
  filter_upwards [hr.pos, (old_limit hr B).eventually
      (gt_mem_nhds (show -(B^3) < -(B^3)/2 by linarith)),
      hz.eventually (lt_mem_nhds (show -(B^3)/2 < 0 by linarith))]
      with i hi h1 h2
  have h : x i ^ 2 * test 3 B (x i) ≤ x i ^ 2 * C := by
    rw [mul_comm _ C]
    exact (lt_trans h1 h2).le
  exact le_of_mul_le_mul_left h (by positivity)

end
end OuterWeights.Path
