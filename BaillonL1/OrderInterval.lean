/-
The order interval `0 ≤ f ≤ 1` in `L¹[0,1]` and the map which sends `f` to the indicator of the
region under its graph, transported to `[0,1]` by a measure preserving map to the square.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

open MeasureTheory Set unitInterval Filter
open scoped ENNReal

noncomputable section

namespace BaillonL1

/-- The Banach space `L¹[0,1]`. -/
abbrev L1I : Type := Lp ℝ 1 (volume : Measure I)

/-- The constant function one. -/
def one : L1I := Lp.const 1 volume (1 : ℝ)

/-- The order interval `0 ≤ f ≤ 1`. -/
def interval : Set L1I := {f | ∀ᵐ t, 0 ≤ f t ∧ f t ≤ 1}

lemma one_coe : ∀ᵐ t : I, one t = 1 := Lp.coeFn_const ..

lemma sub_coe (f g : L1I) : ∀ᵐ t : I, (f - g) t = f t - g t := by
  filter_upwards [Lp.coeFn_sub f g] with t h; rw [h]; rfl

/-- There is a measurable map from `[0,1]` to the square which carries Lebesgue measure to
Lebesgue measure. -/
lemma exists_square : ∃ θ : I → I × I, MeasurePreserving θ volume (volume.prod volume) := by
  obtain ⟨θ, hθ, h⟩ := Measure.exists_measurable_map_eq
    ((volume : Measure I).prod (volume : Measure I))
  exact ⟨θ, hθ, h⟩

/-- A fixed measure preserving map from the interval to the square. -/
def square : I → I × I := exists_square.choose

lemma square_mp : MeasurePreserving square volume (volume.prod volume) := exists_square.choose_spec

/-- The subgraph construction works for any parametrization with the prescribed law. -/
structure Parametrization where
  θ : I → I × I
  mp : MeasurePreserving θ volume (volume.prod volume)

namespace Parametrization

variable (q : Parametrization)

lemma meas_fst : Measurable fun t ↦ (q.θ t).1 := q.mp.measurable.fst

lemma meas_snd : Measurable fun t ↦ (q.θ t).2 := q.mp.measurable.snd

lemma fst_mp : MeasurePreserving (fun t ↦ (q.θ t).1) volume volume :=
  measurePreserving_fst.comp q.mp

lemma snd_mp : MeasurePreserving (fun t ↦ (q.θ t).2) volume volume :=
  measurePreserving_snd.comp q.mp

/-- The region under the graph of `f`, transported to `[0,1]`. -/
def region (f : L1I) : Set I := {t | ((q.θ t).2 : ℝ) ≤ f (q.θ t).1}

lemma region_meas (f : L1I) : MeasurableSet (q.region f) :=
  measurableSet_le q.meas_snd.subtype_val ((Lp.stronglyMeasurable f).measurable.comp q.meas_fst)

/-- The map `q.S` of the paper. -/
def S (f : L1I) : L1I := indicatorConstLp 1 (q.region_meas f) (measure_ne_top _ _) (1 : ℝ)

lemma S_coe (f : L1I) : ∀ᵐ t : I, q.S f t = (q.region f).indicator (fun _ ↦ (1 : ℝ)) t :=
  indicatorConstLp_coeFn

lemma S_mem (f : L1I) : q.S f ∈ interval := by
  filter_upwards [q.S_coe f] with t h
  rw [h]
  by_cases ht : t ∈ q.region f <;> simp [ht]

/-- The indicators of `r ≤ a` and `r ≤ b` are at distance `|a - b|`. -/
lemma lintegral_threshold (a b : I) :
    ∫⁻ r : I, edist ((if (r : ℝ) ≤ a then 1 else 0 : ℝ)) (if (r : ℝ) ≤ b then 1 else 0 : ℝ)
      = edist (a : ℝ) b := by
  have h : ∀ r : I, edist ((if (r : ℝ) ≤ a then 1 else 0 : ℝ)) (if (r : ℝ) ≤ b then 1 else 0 : ℝ)
      = (uIoc a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) r := by
    intro r
    simp only [indicator, mem_uIoc, Subtype.coe_le_coe]
    by_cases h1 : r ≤ a <;> by_cases h2 : r ≤ b <;>
      simp [h1, h2, not_lt.mpr, edist_dist, not_le.mp]
  simp_rw [h]
  rw [lintegral_indicator_const measurableSet_uIoc, unitInterval.volume_uIoc, one_mul,
    edist_comm]
  rfl

/-- `q.S` preserves distances on the order interval. -/
theorem S_edist {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) :
    edist (q.S f) (q.S g) = edist f g := by
  rw [L1.edist_def, L1.edist_def]
  let F : I × I → ℝ≥0∞ := fun z ↦
    edist ((if (z.2 : ℝ) ≤ f z.1 then 1 else 0 : ℝ)) (if (z.2 : ℝ) ≤ g z.1 then 1 else 0 : ℝ)
  have mf : Measurable fun z : I × I ↦ f z.1 :=
    (Lp.stronglyMeasurable f).measurable.comp measurable_fst
  have mg : Measurable fun z : I × I ↦ g z.1 :=
    (Lp.stronglyMeasurable g).measurable.comp measurable_fst
  have hF : Measurable F := by
    refine Measurable.edist (Measurable.ite ?_ measurable_const measurable_const)
      (Measurable.ite ?_ measurable_const measurable_const)
    · exact measurableSet_le measurable_snd.subtype_val mf
    · exact measurableSet_le measurable_snd.subtype_val mg
  calc ∫⁻ t, edist (q.S f t) (q.S g t) = ∫⁻ t, F (q.θ t) := by
        refine lintegral_congr_ae ?_
        filter_upwards [q.S_coe f, q.S_coe g] with t h1 h2
        rw [h1, h2]; simp only [F, indicator, region, mem_ofPred_eq]; congr
    _ = ∫⁻ z, F z ∂(volume.prod volume) := q.mp.lintegral_comp hF
    _ = ∫⁻ s, ∫⁻ r, F (s, r) := lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ s, edist (f s) (g s) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hf, hg] with s h1 h2
        exact lintegral_threshold ⟨f s, h1⟩ ⟨g s, h2⟩

/-- On indicators the map `q.S` is composition with the first coordinate of the parametrization. -/
lemma S_of_indicator {F : L1I} {A : Set I} (h : ∀ᵐ t : I, F t = A.indicator (fun _ ↦ (1 : ℝ)) t) :
    ∀ᵐ t : I, q.S F t = A.indicator (fun _ ↦ (1 : ℝ)) (q.θ t).1 := by
  have h1 : ∀ᵐ t : I, F (q.θ t).1 = A.indicator (fun _ ↦ (1 : ℝ)) (q.θ t).1 :=
    q.fst_mp.quasiMeasurePreserving.ae h
  have h2 : ∀ᵐ t : I, (q.θ t).2 ≠ 0 :=
    q.snd_mp.quasiMeasurePreserving.ae (p := fun r : I ↦ r ≠ 0) (by simp [ae_iff])
  filter_upwards [q.S_coe F, h1, h2] with t h3 h4 h5
  have h6 : 0 < ((q.θ t).2 : ℝ) := lt_of_le_of_ne (q.θ t).2.2.1 fun h ↦ h5 (Subtype.ext h.symm)
  rw [h3]
  by_cases hA : (q.θ t).1 ∈ A
  · have : t ∈ q.region F := by simp [region, h4, hA, (q.θ t).2.2.2]
    simp [this, hA]
  · have : t ∉ q.region F := by simp [region, h4, hA, h6]
    simp [this, hA]

/-- The key identity: `q.S (1 - f) = 1 - q.S f` for `f` in the range of `q.S`. -/
theorem S_one_sub (f : L1I) : q.S (one - q.S f) = one - q.S (q.S f) := by
  have h1 := q.S_of_indicator (q.S_coe f)
  have h2 : ∀ᵐ t : I, (one - q.S f) t = (q.region f)ᶜ.indicator (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [sub_coe one (q.S f), one_coe, q.S_coe f] with t a b c
    rw [a, b, c]
    by_cases ht : t ∈ q.region f <;> simp [ht]
  have h3 := q.S_of_indicator h2
  refine Lp.ext ?_
  filter_upwards [h1, h3, sub_coe one (q.S (q.S f)), one_coe] with t a b c d
  rw [b, c, d, a]
  by_cases ht : (q.θ t).1 ∈ q.region f <;> simp [ht]

/-- `q.S f` and `1 - q.S f` are at distance one. -/
theorem S_gap (f : L1I) : edist (q.S f) (one - q.S f) = 1 := by
  rw [L1.edist_def]
  have : ∀ᵐ t : I, edist (q.S f t) ((one - q.S f) t) = 1 := by
    filter_upwards [sub_coe one (q.S f), one_coe, q.S_coe f] with t a b c
    rw [a, b, c]
    by_cases ht : t ∈ q.region f <;> simp [ht, edist_dist]
  rw [lintegral_congr_ae this]; simp

lemma S_norm {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) :
    ‖q.S f - q.S g‖ = ‖f - g‖ := by
  rw [← dist_eq_norm, ← dist_eq_norm, dist_edist, dist_edist, q.S_edist hf hg]

def T (f : L1I) : L1I := one - q.S f

lemma T_norm {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) :
    ‖q.T f - q.T g‖ = ‖f - g‖ := by
  rw [show q.T f - q.T g = -(q.S f - q.S g) by simp [T], norm_neg, q.S_norm hf hg]

lemma gap (f : L1I) : ‖q.S f - q.T f‖ = 1 := by
  rw [← dist_eq_norm, dist_edist, T, q.S_gap, ENNReal.toReal_one]

end Parametrization

/-- A choice for the existential statements and the construction on levels. -/
def chosen : Parametrization := ⟨square, square_mp⟩

abbrev region := chosen.region
abbrev S := chosen.S
lemma S_mem (f : L1I) : S f ∈ interval := chosen.S_mem f
lemma S_coe (f : L1I) : ∀ᵐ t : I, S f t = (region f).indicator (fun _ ↦ (1 : ℝ)) t :=
  chosen.S_coe f
theorem S_one_sub (f : L1I) : S (one - S f) = one - S (S f) := chosen.S_one_sub f

end BaillonL1
