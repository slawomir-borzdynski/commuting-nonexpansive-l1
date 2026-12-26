/-
The two examples in `L¹[0,1]`.
-/
module

public import BaillonL1.Levels
public import BaillonL1.Embedding

@[expose] public section

open MeasureTheory Set unitInterval Filter

noncomputable section

namespace BaillonL1

/-! ### Baillon's question -/

/-- The second map on the order interval. -/
abbrev T := chosen.T

lemma T_mem (f : L1I) : T f ∈ interval := one_sub_mem (S_mem f)

lemma T_dist {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) : ‖T f - T g‖ = ‖f - g‖ :=
  chosen.T_norm hf hg

lemma S_T (f : L1I) : S (T f) = T (S f) := S_one_sub f

lemma S_T_gap (f : L1I) : ‖S f - T f‖ = 1 := chosen.gap f

lemma interval_eq : interval = Icc (0 : L1I) one := by
  ext f
  rw [mem_Icc, ← nonneg_iff, ← Lp.coeFn_le]
  constructor
  · intro h
    refine ⟨nonneg_of_mem h, ?_⟩
    filter_upwards [h, one_coe] with t a b
    rw [b]; exact a.2
  · rintro ⟨h1, h2⟩
    filter_upwards [h1, h2, one_coe] with t a b c
    exact ⟨a, c ▸ b⟩

lemma isClosed_interval : IsClosed interval := by
  rw [interval_eq]; exact isClosed_Icc

lemma convex_interval : Convex ℝ interval := by
  intro f hf g hg a b ha hb hab
  filter_upwards [hf, hg, Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g]
    with t h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5]
  change 0 ≤ a * f t + b * g t ∧ a * f t + b * g t ≤ 1
  constructor
  · nlinarith [mul_nonneg ha h1.1, mul_nonneg hb h2.1]
  · nlinarith [mul_le_mul_of_nonneg_left h1.2 ha, mul_le_mul_of_nonneg_left h2.2 hb]

lemma dist_interval {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) : dist f g ≤ 1 := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  calc ∫ t : I, ‖(f - g) t‖ ≤ ∫ _ : I, (1 : ℝ) := by
        refine integral_mono_ae (L1.integrable_coeFn _).norm (integrable_const _) ?_
        filter_upwards [hf, hg, sub_coe f g] with t a b c
        rw [c, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [a.1, a.2, b.1, b.2]
    _ = 1 := by simp

lemma diam_interval : Metric.diam interval = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦
    dist_interval hx hy) ?_
  have h : dist one 0 = 1 := by rw [dist_zero_right, norm_one']
  rw [← h]
  exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff.2 ⟨1, fun x hx y hy ↦
    dist_interval hx hy⟩) one_mem zero_mem

/-- **A negative answer to Baillon's question in `L¹[0,1]`.**  On the order interval
`{f | 0 ≤ f ≤ 1}`, a closed convex set of diameter one, there are two commuting isometric
embeddings `S` and `T` such that `S f` and `T f` are always at distance one. -/
theorem baillon : interval.Nonempty ∧ Convex ℝ interval ∧ IsClosed interval ∧
    Metric.diam interval = 1 ∧ MapsTo S interval interval ∧ MapsTo T interval interval ∧
    (∀ f ∈ interval, ∀ g ∈ interval, ‖S f - S g‖ = ‖f - g‖) ∧
    (∀ f ∈ interval, ∀ g ∈ interval, ‖T f - T g‖ = ‖f - g‖) ∧
    (∀ f ∈ interval, S (T f) = T (S f)) ∧ ∀ f ∈ interval, ‖S f - T f‖ = 1 :=
  ⟨⟨0, zero_mem⟩, convex_interval, isClosed_interval, diam_interval, fun f _ ↦ S_mem f,
    fun f _ ↦ T_mem f, fun _ hf _ hg ↦ S_dist hf hg, fun _ hf _ hg ↦ T_dist hf hg,
    fun f _ ↦ S_T f, fun f _ ↦ S_T_gap f⟩

/-- The two maps have no common approximate fixed points. -/
theorem baillon_displacement (f : L1I) : 1 / 2 ≤ max ‖S f - f‖ ‖T f - f‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (S f) f (T f)
  rw [S_T_gap, norm_sub_rev f] at h
  rcases le_total ‖S f - f‖ ‖T f - f‖ with h1 | h1
  · rw [max_eq_right h1]; linarith
  · rw [max_eq_left h1]; linarith

/-- The constant function `1 / 2`. -/
def half : L1I := (1 / 2 : ℝ) • one

lemma half_mem : half ∈ interval := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) one, one_coe] with t h1 h2
  rw [half, h1, Pi.smul_apply, h2]; norm_num

/-- The bound for the displacement is attained at the constant function `1 / 2`. -/
theorem Parametrization.displacement_half (q : Parametrization) :
    ‖q.S half - half‖ = 1 / 2 ∧ ‖q.T half - half‖ = 1 / 2 := by
  have h : ‖q.S half - half‖ = 1 / 2 := by
    rw [L1.norm_eq_integral_norm]
    have : ∀ᵐ t : I, ‖(q.S half - half) t‖ = 1 / 2 := by
      filter_upwards [sub_coe (q.S half) half, Lp.coeFn_smul (1 / 2 : ℝ) one, one_coe,
        q.S_coe half] with t h1 h2 h3 h4
      have h5 : half t = 1 / 2 := by rw [half, h2, Pi.smul_apply, h3]; norm_num
      rw [h1, h5]
      rw [h4]
      by_cases ht : t ∈ q.region half <;> simp [ht]
      norm_num [abs_of_pos, abs_of_neg]
    rw [integral_congr_ae this]; simp
  refine ⟨h, ?_⟩
  have h1 : q.T half - half = -(q.S half - half) := by
    have h2 : one = half + half := by rw [half, ← add_smul]; norm_num
    rw [Parametrization.T]; nth_rewrite 1 [h2]; abel
  rw [h1, norm_neg, h]

theorem displacement_half : ‖S half - half‖ = 1 / 2 ∧ ‖T half - half‖ = 1 / 2 :=
  chosen.displacement_half

/-! ### Kirk's question -/

/-- **A negative answer to a question of Kirk in `L¹[0,1]`.**  For each `0 < ε < 1` there are a
closed convex set of diameter one in `L¹[0,1]` and two commuting self-maps of this set which
strictly decrease all positive distances and whose values at each point are at distance at least
`1 - ε`. -/
theorem kirk (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : ∃ (C : Set L1I) (P Q : L1I → L1I),
    C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧ Metric.diam C = 1 ∧ MapsTo P C C ∧ MapsTo Q C C ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ‖P x - P y‖ < ‖x - y‖) ∧
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ‖Q x - Q y‖ < ‖x - y‖) ∧
    (∀ x ∈ C, P (Q x) = Q (P x)) ∧ ∀ x ∈ C, 1 - ε ≤ ‖P x - Q x‖ := by
  let e : Eps := ⟨ε, h0, h1⟩
  let φ : X →ₗᵢ[ℝ] L1I := embed J
  let ψ : L1I → X := Function.invFun φ
  have hψ : ∀ x, ψ (φ x) = x := Function.leftInverse_invFun φ.injective
  refine ⟨φ '' C e, φ ∘ P e ∘ ψ, φ ∘ Q e ∘ ψ, ⟨_, mem_image_of_mem φ (vertex_mem false)⟩,
    convex_C.linear_image φ.toLinearMap, φ.isometry.isClosedEmbedding.isClosedMap _ isClosed_C,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [φ.isometry.diam_image, diam_C]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨P e x, P_mem hx, by simp [hψ]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Q e x, Q_mem hx, by simp [hψ]⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [Function.comp_apply, hψ, ← map_sub, LinearIsometry.norm_map]
    exact P_strict hx hy fun h ↦ hxy (h ▸ rfl)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    simp only [Function.comp_apply, hψ, ← map_sub, LinearIsometry.norm_map]
    exact Q_strict hx hy fun h ↦ hxy (h ▸ rfl)
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, hψ, P_Q hx]
  · rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, hψ, ← map_sub, LinearIsometry.norm_map]
    exact P_Q_gap hx

end BaillonL1
