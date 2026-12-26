/-
Approximate fixed points of a nonexpansive map on a bounded convex set.
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Set

namespace BaillonL1

/-- A nonexpansive self-map of a nonempty bounded convex set has approximate fixed points. -/
theorem exists_approx {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set F} {G : F → F}
    (hne : C.Nonempty) (hc : Convex ℝ C) (hd : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1)
    (hG : MapsTo G C C) (h : ∀ x ∈ C, ∀ y ∈ C, ‖G x - G y‖ ≤ ‖x - y‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ‖G x - x‖ < ε := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨s, hs0, hs1, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s < ε / 2 := by
    refine ⟨min (1 / 2) (ε / 4), by positivity, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact (min_le_right _ _).trans_lt (by linarith)
  let H : F → F := fun x ↦ (1 - s) • G x + s • a
  have hH : MapsTo H C C := fun x hx ↦ hc (hG hx) ha (by linarith) hs0.le (by ring)
  have hit : ∀ n, H^[n] a ∈ C := fun n ↦ hH.iterate n ha
  have hstep : ∀ x ∈ C, ∀ y ∈ C, ‖H x - H y‖ ≤ (1 - s) * ‖x - y‖ := by
    intro x hx y hy
    have : H x - H y = (1 - s) • (G x - G y) := by simp only [H, smul_sub]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left (h x hx y hy) (by linarith)
  have hn : ∀ n, ‖H (H^[n] a) - H^[n] a‖ ≤ (1 - s) ^ n := by
    intro n
    induction n with
    | zero => simpa using hd _ (hH ha) _ ha
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (hstep _ (hH (hit n)) _ (hit n)).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by linarith : 1 - s < 1)
  refine ⟨H^[n] a, hit n, ?_⟩
  have h1 : ‖G (H^[n] a) - H (H^[n] a)‖ ≤ s := by
    have : G (H^[n] a) - H (H^[n] a) = s • (G (H^[n] a) - a) := by
      simp only [H, smul_sub, sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    exact mul_le_of_le_one_right hs0.le (hd _ (hG (hit n)) _ ha)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (G (H^[n] a)) (H (H^[n] a)) (H^[n] a)
  linarith [hn n]

end BaillonL1
