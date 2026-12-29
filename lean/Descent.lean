import OuterWeights

/-!
# Descent on nested cutoffs

The input is one localized inequality at each degree, not a conclusion
about convergence. All the energy sequences refer to the cutoffs already
chosen for their own degrees. No single common cutoff is assumed.
-/

open Filter Topology

namespace OuterWeights
variable {ι : Type*} {l : Filter ι} {E : ℕ → ι → ℝ} {a b : ℕ}

/-- A single step with an arbitrary vanishing signed error. -/
def Step (l : Filter ι) (E : ℕ → ι → ℝ) (j : ℕ) : Prop :=
  ∃ C : ℝ, ∃ e : ι → ℝ, 0 ≤ C ∧ Tendsto e l (𝓝 0) ∧
    ∀ᶠ x in l, 0 ≤ E j x ∧ E j x ≤ C * E (j+1) x + e x

theorem Step.pass {j : ℕ} (h : Step l E j)
    (hnext : Tendsto (E (j+1)) l (𝓝 0)) : Tendsto (E j) l (𝓝 0) := by
  obtain ⟨C,e,_,he,bnd⟩ := h
  have hz : Tendsto (fun x => C * E (j+1) x + e x) l (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hnext.const_mul C).add he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (bnd.mono fun _ h => h.1) (bnd.mono fun _ h => h.2)

/-- All intermediate bounds follow, with no regularity in the index j. -/
theorem descent (hab : a ≤ b) (hstart : Tendsto (E b) l (𝓝 0))
    (steps : ∀ j, a ≤ j → j < b → Step l E j) :
    ∀ j, a ≤ j → j ≤ b → Tendsto (E j) l (𝓝 0) := by
  induction b, hab using Nat.le_induction with
  | base =>
    intro j hj hk
    rwa [Nat.le_antisymm hk hj]
  | succ b hbase ih =>
    intro j hj hk
    rcases Nat.eq_or_lt_of_le hk with heq|hlt
    · rwa [heq]
    · have hb := (steps b hbase (by omega)).pass hstart
      exact ih hb (fun i hi hi' => steps i hi (by omega)) j hj (by omega)

/-- Dropping even one required link invalidates the abstract inference.
The counterexample is identically one through degree m and zero above. -/
theorem missing_step [l.NeBot] (m : ℕ) (hl : a ≤ m) (hh : m < b) :
    ∃ U : ℕ → ι → ℝ, (∀ j x, 0 ≤ U j x) ∧ Tendsto (U b) l (𝓝 0) ∧
      (∀ j, a ≤ j → j < b → j ≠ m → Step l U j) ∧ ¬ Tendsto (U a) l (𝓝 0) := by
  let U : ℕ → ι → ℝ := fun j _ => if j ≤ m then 1 else 0
  refine ⟨U,?_,?_,?_,?_⟩
  · intro j x
    dsimp [U]
    split <;> norm_num
  · simpa only [U, ite_eq_right (not_le.mpr hh)] using
      (tendsto_const_nhds : Tendsto (fun _ : ι => (0:ℝ)) l (𝓝 0))
  · intro j _ _ hne
    refine ⟨1,fun _ => 0,zero_le_one,tendsto_const_nhds,Eventually.of_forall ?_⟩
    intro x
    by_cases hj : j ≤ m
    · have hs : j+1 ≤ m := by omega
      simp [U,hj,hs]
    · have hs : ¬ j+1 ≤ m := by omega
      simp [U,hj,hs]
  · intro h
    have h1 : Tendsto (U a) l (𝓝 1) := by
      simpa only [U, ite_eq_left hl] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (1:ℝ)) l (𝓝 1))
    exact one_ne_zero (tendsto_nhds_unique h1 h)

inductive Case where
  | simple | positive | negativeQuartic | negativeQuintic

def Case.degree : Case → ℕ
  | .simple | .positive => 10
  | .negativeQuartic => 12
  | .negativeQuintic => 14

theorem outer_descent (c : Case) (base : Tendsto (E c.degree) l (𝓝 0))
    (step : ∀ j, 7 ≤ j → j < c.degree → Step l E j) :
    ∀ j, 7 ≤ j → j ≤ c.degree → Tendsto (E j) l (𝓝 0) :=
  descent (by cases c <;> decide) base step

end OuterWeights
