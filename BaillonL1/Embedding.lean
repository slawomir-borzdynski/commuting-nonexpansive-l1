/-
A linear isometric embedding of the `ℓ¹`-sum of countably many copies of `L¹[0,1]` into `L¹[0,1]`.
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Representation

@[expose] public section

open MeasureTheory Set unitInterval Filter
open scoped ENNReal

noncomputable section

namespace BaillonL1

variable {J : Type} [Countable J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J]

/-- There is a random index together with an independent uniform variable on `[0,1]`. -/
lemma exists_split (J : Type) [Countable J] [Nonempty J] [MeasurableSpace J]
    [DiscreteMeasurableSpace J] : ∃ (ν : Measure J) (θ : I → J × I), IsProbabilityMeasure ν ∧
      (∀ j, ν {j} ≠ 0) ∧ MeasurePreserving θ volume (ν.prod volume) := by
  obtain ⟨p, hp, hs⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero J
  let μ : Measure J := Measure.sum fun j ↦ (p j : ℝ≥0∞) • Measure.dirac j
  have hμ : ∀ j, μ {j} ≠ 0 := fun j hj ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton j)] at hj
    simpa [(hp j).ne'] using ENNReal.tsum_eq_zero.1 hj j
  have h1 : μ univ ≠ ∞ := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simpa using hs.ne_top
  have h2 : NeZero μ := ⟨by
    intro h
    obtain ⟨j⟩ := ‹Nonempty J›
    exact hμ j (by rw [h]; rfl)⟩
  have : IsFiniteMeasure μ := ⟨h1.lt_top⟩
  obtain ⟨θ, hθ, h⟩ := Measure.exists_measurable_map_eq
    (((μ univ)⁻¹ • μ).prod (volume : Measure I))
  exact ⟨_, θ, inferInstance, fun j hj ↦ by simp [h1, hμ j] at hj, hθ, h⟩

/-- The measure on the index set. -/
def idx (J : Type) [Countable J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J] :
    Measure J := (exists_split J).choose

/-- The measure preserving map which splits the interval. -/
def split (J : Type) [Countable J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J] :
    I → J × I := (exists_split J).choose_spec.choose

instance : IsProbabilityMeasure (idx J) := (exists_split J).choose_spec.choose_spec.1

lemma idx_ne (j : J) : idx J {j} ≠ 0 := (exists_split J).choose_spec.choose_spec.2.1 j

lemma split_mp : MeasurePreserving (split J) volume ((idx J).prod volume) :=
  (exists_split J).choose_spec.choose_spec.2.2

/-- The function on the product which represents a point of the `ℓ¹`-sum. -/
def glue (x : ∀ _ : J, Lp ℝ 1 (volume : Measure I)) (z : J × I) : ℝ :=
  ((idx J).real {z.1})⁻¹ * x z.1 z.2

lemma glue_meas (x : ∀ _ : J, Lp ℝ 1 (volume : Measure I)) : Measurable (glue x) :=
  measurable_from_prod_countable_right fun j ↦
    (Lp.stronglyMeasurable (x j)).measurable.const_mul ((idx J).real {j})⁻¹

lemma lintegral_glue (x : ∀ _ : J, Lp ℝ 1 (volume : Measure I)) :
    ∫⁻ t, ‖glue x (split J t)‖ₑ = ∑' j, ‖x j‖ₑ := by
  rw [split_mp.lintegral_comp (f := fun z ↦ ‖glue x z‖ₑ) (glue_meas x).enorm,
    lintegral_prod _ (glue_meas x).enorm.aemeasurable, lintegral_countable']
  refine tsum_congr fun j ↦ ?_
  have h0 : (idx J).real {j} ≠ 0 := by
    simp [Measure.real, ENNReal.toReal_eq_zero_iff, idx_ne j]
  have h1 : ‖((idx J).real {j})⁻¹‖ₑ * idx J {j} = 1 := by
    rw [enorm_inv h0, Real.enorm_of_nonneg measureReal_nonneg, ofReal_measureReal]
    exact ENNReal.inv_mul_cancel (idx_ne j) (measure_ne_top _ _)
  simp only [glue, enorm_mul]
  rw [lintegral_const_mul _ (Lp.stronglyMeasurable (x j)).measurable.enorm, mul_right_comm, h1,
    one_mul, Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable _)]

/-- The points of the `ℓ¹`-sum. -/
abbrev Sum1 (J : Type) : Type := lp (fun _ : J ↦ Lp ℝ 1 (volume : Measure I)) 1

omit [Countable J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J] in
lemma enorm_sum1 (x : Sum1 J) : ∑' j, ‖x j‖ₑ = ‖x‖ₑ := by
  have h : HasSum (fun j ↦ ‖x j‖) ‖x‖ := by simpa using lp.hasSum_norm (p := 1) (by simp) x
  simp_rw [← ofReal_norm]
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h.summable]

lemma integrable_glue (x : Sum1 J) : Integrable (fun t ↦ glue x (split J t)) := by
  refine ⟨((glue_meas x).comp split_mp.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_glue, enorm_sum1]
  exact enorm_lt_top

/-- A property which holds almost everywhere on each copy of the interval holds almost everywhere
after splitting. -/
lemma ae_split {q : J → I → Prop} (h : ∀ j, ∀ᵐ s : I, q j s) :
    ∀ᵐ t : I, q (split J t).1 (split J t).2 := by
  refine split_mp.quasiMeasurePreserving.ae (p := fun z ↦ q z.1 z.2) ?_
  have : ∀ᵐ z ∂(idx J).prod (volume : Measure I), ∀ j, z.1 = j → q j z.2 := by
    rw [ae_all_iff]
    intro j
    have := (Measure.quasiMeasurePreserving_snd (μ := idx J) (ν := (volume : Measure I))).ae (h j)
    filter_upwards [this] with z hz _ using hz
  filter_upwards [this] with z hz using hz _ rfl

/-- The `ℓ¹`-sum of countably many copies of `L¹[0,1]` embeds isometrically into `L¹[0,1]`. -/
def embed (J : Type) [Countable J] [Nonempty J] [MeasurableSpace J] [DiscreteMeasurableSpace J] :
    Sum1 J →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure I) where
  toFun x := (integrable_glue x).toL1 _
  map_add' x y := by
    rw [← Integrable.toL1_add]
    refine (Integrable.toL1_eq_toL1_iff _ _ _ _).2 ?_
    have h : ∀ j, ∀ᵐ s : I, (x + y) j s = x j s + y j s := fun j ↦ Lp.coeFn_add (x j) (y j)
    filter_upwards [ae_split h] with t ht
    simp only [glue, Pi.add_apply]
    rw [ht]; ring
  map_smul' c x := by
    rw [RingHom.id_apply, ← Integrable.toL1_smul]
    refine (Integrable.toL1_eq_toL1_iff _ _ _ _).2 ?_
    have h : ∀ j, ∀ᵐ s : I, (c • x) j s = c * x j s := fun j ↦ Lp.coeFn_smul c (x j)
    filter_upwards [ae_split h] with t ht
    simp only [glue, smul_eq_mul]
    rw [ht]; ring
  norm_map' x := by
    change ‖(integrable_glue x).toL1 _‖ = _
    rw [Integrable.norm_toL1_eq_lintegral_norm]
    simp_rw [ofReal_norm]
    rw [lintegral_glue, enorm_sum1, toReal_enorm]

end BaillonL1
