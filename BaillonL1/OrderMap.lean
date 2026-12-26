/-
Further properties of the map `S`: integrals, monotonicity and the dual map.
-/
module

public import BaillonL1.OrderInterval

@[expose] public section

open MeasureTheory Set unitInterval Filter
open scoped ENNReal

noncomputable section

namespace BaillonL1

/-! ### Further properties of the map `S` -/

/-- The integral on `L¹[0,1]`. -/
def mass (f : L1I) : ℝ := ∫ t, f t

lemma mass_add (f g : L1I) : mass (f + g) = mass f + mass g := by
  unfold mass
  rw [← integral_add (L1.integrable_coeFn f) (L1.integrable_coeFn g)]
  exact integral_congr_ae (Lp.coeFn_add f g)

lemma mass_smul (c : ℝ) (f : L1I) : mass (c • f) = c * mass f := by
  unfold mass
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with t h
  rw [h]; rfl

lemma mass_zero : mass 0 = 0 := by simpa using mass_smul 0 0

lemma mass_sub (f g : L1I) : mass (f - g) = mass f - mass g := by
  have := mass_add (f - g) g
  rw [sub_add_cancel] at this; linarith

lemma abs_mass_le (f : L1I) : |mass f| ≤ ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  exact norm_integral_le_integral_norm (fun t ↦ f t)

lemma mass_eq_norm {f : L1I} (h : ∀ᵐ t : I, 0 ≤ f t) : mass f = ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [h] with t ht
  simp [Real.norm_eq_abs, abs_of_nonneg ht]

lemma mass_one : mass one = 1 := by
  unfold mass
  rw [integral_congr_ae one_coe]; simp

lemma zero_coe : ∀ᵐ t : I, (0 : L1I) t = 0 := Lp.coeFn_zero ℝ 1 volume

lemma S_zero : S 0 = 0 := by
  have h0 : ∀ᵐ t : I, (0 : L1I) t = (∅ : Set I).indicator (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [zero_coe] with t h; rw [h]; simp
  refine Lp.ext ?_
  filter_upwards [chosen.S_of_indicator h0, zero_coe] with t a b
  rw [a, b]; simp

lemma S_one : S one = one := by
  have h0 : ∀ᵐ t : I, one t = (univ : Set I).indicator (fun _ ↦ (1 : ℝ)) t := by
    filter_upwards [one_coe] with t h; simp [h]
  refine Lp.ext ?_
  filter_upwards [chosen.S_of_indicator h0, one_coe] with t a b
  rw [a, b]; simp

lemma zero_mem : (0 : L1I) ∈ interval := by
  filter_upwards [zero_coe] with t h; rw [h]; simp

lemma one_mem : one ∈ interval := by
  filter_upwards [one_coe] with t h; simp [h]

lemma one_sub_mem {f : L1I} (h : f ∈ interval) : one - f ∈ interval := by
  filter_upwards [h, sub_coe one f, one_coe] with t a b c
  rw [b, c]; constructor <;> linarith [a.1, a.2]

lemma S_dist {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) : ‖S f - S g‖ = ‖f - g‖ :=
  chosen.S_norm hf hg

lemma nonneg_of_mem {f : L1I} (h : f ∈ interval) : ∀ᵐ t : I, 0 ≤ f t := by
  filter_upwards [h] with t a using a.1

lemma mass_S {f : L1I} (hf : f ∈ interval) : mass (S f) = mass f := by
  rw [mass_eq_norm (nonneg_of_mem (S_mem f)), mass_eq_norm (nonneg_of_mem hf)]
  simpa [S_zero] using S_dist hf zero_mem

/-- The dual map `g ↦ 1 - S (1 - g)`. -/
def S' (g : L1I) : L1I := one - S (one - g)

lemma S'_mem (g : L1I) : S' g ∈ interval := one_sub_mem (S_mem _)

lemma S'_S (f : L1I) : S' (S f) = S (S f) := by simp [S', S_one_sub]

lemma S_S' (g : L1I) : S (S' g) = one - S (S (one - g)) := S_one_sub _

lemma S'_S' (g : L1I) : S' (S' g) = S (S' g) := by rw [S_S']; simp [S']

lemma S'_zero : S' 0 = 0 := by simp [S', S_one]

lemma S'_dist {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) :
    ‖S' f - S' g‖ = ‖f - g‖ := by
  have := S_dist (one_sub_mem hf) (one_sub_mem hg)
  rw [show S' f - S' g = -(S (one - f) - S (one - g)) by simp [S'], norm_neg, this,
    show one - f - (one - g) = -(f - g) by abel, norm_neg]

lemma mass_S' {g : L1I} (hg : g ∈ interval) : mass (S' g) = mass g := by
  rw [S', mass_sub, mass_S (one_sub_mem hg), mass_sub]; ring

lemma S_mono {f g : L1I} (h : ∀ᵐ t : I, f t ≤ g t) : ∀ᵐ t : I, S f t ≤ S g t := by
  filter_upwards [S_coe f, S_coe g, chosen.fst_mp.quasiMeasurePreserving.ae h] with t a b c
  rw [a, b]
  by_cases ht : t ∈ region f
  · have : t ∈ region g := le_trans ht c
    simp [ht, this]
  · by_cases ht' : t ∈ region g <;> simp [ht, ht']

lemma S_zero_or_one (f : L1I) : ∀ᵐ t : I, S f t = 0 ∨ S f t = 1 := by
  filter_upwards [S_coe f] with t a
  rw [a]; by_cases ht : t ∈ region f <;> simp [ht]

/-- If `f + g ≤ 1`, then `S f + S' g ≤ 1`. -/
lemma S_add_S'_le {f g : L1I} (h : ∀ᵐ t : I, f t + g t ≤ 1) : ∀ᵐ t : I, S f t + S' g t ≤ 1 := by
  have h1 : ∀ᵐ t : I, f t ≤ (one - g) t := by
    filter_upwards [h, sub_coe one g, one_coe] with t a b c
    rw [b, c]; linarith
  filter_upwards [S_mono h1, sub_coe one (S (one - g)), one_coe] with t a b c
  change S f t + (one - S (one - g)) t ≤ 1
  rw [b, c]; linarith

/-- If `f + g ≤ 1`, then `S f` and `S' g` are indicators of disjoint sets. -/
lemma S_sub_S'_norm {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval)
    (h : ∀ᵐ t : I, f t + g t ≤ 1) : ‖S f - S' g‖ = mass f + mass g := by
  have h1 : ∀ᵐ t : I, f t ≤ (one - g) t := by
    filter_upwards [h, sub_coe one g, one_coe] with t a b c
    rw [b, c]; linarith
  rw [← mass_S hf, ← mass_S' hg, ← mass_add, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [S_mono h1, sub_coe one (S (one - g)), one_coe, S_zero_or_one f,
    S_zero_or_one (one - g), sub_coe (S f) (S' g), Lp.coeFn_add (S f) (S' g)] with t a b c d e k l
  have m : S' g t = 1 - S (one - g) t := by change (one - S (one - g)) t = _; rw [b, c]
  rw [k, l, Pi.add_apply, m]
  rcases d with d | d <;> rcases e with e | e <;> rw [d, e] at a ⊢
  · norm_num
  · norm_num
  · exact absurd a (by norm_num)
  · norm_num

end BaillonL1
