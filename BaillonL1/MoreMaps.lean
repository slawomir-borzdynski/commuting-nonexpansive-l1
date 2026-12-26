/-
Finitely many commuting isometric embeddings of a closed convex set of diameter one, with the best
possible lower bound for the largest displacement.
-/
module

public import BaillonL1.ApproxFixedPoints
public import BaillonL1.SumBound

@[expose] public section

open Set Filter Topology

noncomputable section

namespace BaillonL1

/-- A map on a dense subset which preserves distances extends to the closure. -/
theorem exists_extension {X K : Type} [MetricSpace K] [CompleteSpace K] {e : X → K}
    (he : DenseRange e) (φ : X → X) (h : ∀ x y, dist (e (φ x)) (e (φ y)) = dist (e x) (e y)) :
    ∃ f : K → K, Isometry f ∧ ∀ x, f (e x) = e (φ x) := by
  choose r hr using fun y : range e ↦ y.2
  let g : range e → K := fun y ↦ e (φ (r y))
  have hg : Isometry g := Isometry.of_dist_eq fun y y' ↦ by
    simp only [g, h, hr]; rfl
  have hd : Dense (range e) := he
  have hc : Continuous (hd.extend g) := (hd.uniformContinuous_extend hg.uniformContinuous).continuous
  have hx : ∀ x, hd.extend g (e x) = e (φ x) := by
    intro x
    refine (hd.extend_eq hg.continuous ⟨e x, x, rfl⟩).trans ?_
    rw [← dist_eq_zero]
    simp only [g, h, hr, dist_self]
  refine ⟨hd.extend g, Isometry.of_dist_eq fun y y' ↦ ?_, hx⟩
  refine he.induction_on₂ (p := fun y y' ↦ dist (hd.extend g y) (hd.extend g y') = dist y y')
    ?_ ?_ y y'
  · exact isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  · intro x x'
    rw [hx, hx, h]

namespace Expr

variable (ι : Type)

instance : CompactSpace (tests : Set (Expr ι → ℝ)) := isCompact_iff_compactSpace.1 isCompact_tests

variable {ι}

/-- An expression as a continuous function on the compact set of test functions. -/
def ev (x : Expr ι) : C((tests : Set (Expr ι → ℝ)), ℝ) :=
  ⟨fun f ↦ f.1 x, (continuous_apply x).comp continuous_subtype_val⟩

lemma dist_ev (x y : Expr ι) : dist (ev x) (ev y) = d x y := by
  refine le_antisymm ((ContinuousMap.dist_le (d_nonneg _ _)).2 fun f ↦ ?_) ?_
  · exact le_dst tests_subset f.2 x y
  · refine dst_le dist_nonneg fun f hf ↦ ?_
    exact ContinuousMap.dist_apply_le_dist (f := ev x) (g := ev y) ⟨f, hf⟩

lemma convex_range_ev : Convex ℝ (range (ev : Expr ι → _)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
  refine ⟨mix a b ha hb hab x y, ?_⟩
  ext f
  have hf : f.1 ∈ step tests := step_tests.ge f.2
  exact hf.2.1 a b ha hb hab x y

/-- The construction for an arbitrary finite index set. -/
theorem exists_maps (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (C : Set V) (T : ι → V → V), C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧ Metric.diam C = 1 ∧
      (∀ i, MapsTo (T i) C C) ∧ (∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ = ‖x - y‖) ∧
      (∀ i j, ∀ x ∈ C, T i (T j x) = T j (T i x)) ∧
      ∀ x ∈ C, ∀ y ∈ C, (Fintype.card ι : ℝ) - 1 ≤ ∑ i, ‖T i x - y‖ := by
  classical
  let V := C((tests : Set (Expr ι → ℝ)), ℝ)
  let C : Set V := closure (range ev)
  have hC : IsClosed C := isClosed_closure
  have : CompleteSpace C := hC.completeSpace_coe
  let e : Expr ι → C := fun x ↦ ⟨ev x, subset_closure (mem_range_self x)⟩
  have he : DenseRange e := by
    refine ((denseRange_inclusion_iff (subset_closure (s := range (ev : Expr ι → V)))).2
      Subset.rfl).comp (rangeFactorization_surjective (f := ev)).denseRange (continuous_inclusion _)
  have hd : ∀ x y, dist (e x) (e y) = d x y := dist_ev
  choose f hf hfe using fun i : ι ↦ exists_extension he (u i) fun x y ↦ by rw [hd, hd, d_u]
  have hle : ∀ x y : C, dist x y ≤ 1 := by
    intro x y
    refine he.induction_on₂ (p := fun x y ↦ dist x y ≤ 1)
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const) (fun x y ↦ ?_) x y
    rw [hd]; exact d_le_one _ _
  have hcomm : ∀ i j, ∀ x : C, f i (f j x) = f j (f i x) := by
    intro i j x
    refine he.induction_on (p := fun x ↦ f i (f j x) = f j (f i x)) x
      (isClosed_eq ((hf i).continuous.comp (hf j).continuous)
        ((hf j).continuous.comp (hf i).continuous)) fun x ↦ ?_
    rw [hfe, hfe, hfe, hfe, ← dist_eq_zero, hd, d_u_u]
  have hsum : ∀ x y : C, (Fintype.card ι : ℝ) - 1 ≤ ∑ i, dist (f i x) y := by
    intro x y
    refine he.induction_on₂ (p := fun x y ↦ (Fintype.card ι : ℝ) - 1 ≤ ∑ i, dist (f i x) y)
      (isClosed_le continuous_const (continuous_finsetSum _ fun i _ ↦
        ((hf i).continuous.comp continuous_fst).dist continuous_snd)) (fun x y ↦ ?_) x y
    simp only [hfe, hd]
    exact card_sub_one_le_total x y
  let T : ι → V → V := fun i x ↦ if h : x ∈ C then f i ⟨x, h⟩ else x
  have hT : ∀ i (x : C), T i x = f i x := fun i x ↦ dite_eq_left x.2
  refine ⟨V, inferInstance, inferInstance, inferInstance, C, T, ⟨_, (e base).2⟩,
    convex_range_ev.closure, hC, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦
      hle ⟨x, hx⟩ ⟨y, hy⟩) ?_
    obtain ⟨i⟩ := ‹Nonempty ι›
    have h1 : dist (e (u i base)) (e base) = 1 := by rw [hd, d_u_base]
    rw [← h1]
    exact Metric.dist_le_diam_of_mem (Metric.isBounded_iff.2 ⟨1, fun x hx y hy ↦
      hle ⟨x, hx⟩ ⟨y, hy⟩⟩) (e _).2 (e _).2
  · intro i x hx
    rw [hT i ⟨x, hx⟩]; exact (f i _).2
  · intro i x hx y hy
    rw [hT i ⟨x, hx⟩, hT i ⟨y, hy⟩, ← dist_eq_norm, ← dist_eq_norm]
    exact (hf i).dist_eq ⟨x, hx⟩ ⟨y, hy⟩
  · intro i j x hx
    rw [hT j ⟨x, hx⟩, hT i ⟨x, hx⟩, hT, hT, hcomm]
  · intro x hx y hy
    refine (hsum ⟨x, hx⟩ ⟨y, hy⟩).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hT i ⟨x, hx⟩, ← dist_eq_norm]; rfl

end Expr

/-- **Finitely many commuting maps.**  For each `k ≥ 1` there are a Banach space, a closed convex
subset of diameter one and `k` commuting isometric embeddings of this set into itself such that the
distances from their values at `x` to any point `y` add up to at least `k - 1`. -/
theorem many_maps (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (C : Set V) (T : Fin k → V → V), C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      Metric.diam C = 1 ∧ (∀ i, MapsTo (T i) C C) ∧
      (∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ = ‖x - y‖) ∧
      (∀ i j, ∀ x ∈ C, T i (T j x) = T j (T i x)) ∧
      (∀ x ∈ C, ∀ y ∈ C, (k : ℝ) - 1 ≤ ∑ i, ‖T i x - y‖) ∧
      (∀ x ∈ C, ∀ i j, i ≠ j → ‖T i x - T j x‖ = 1) ∧
      ∀ x ∈ C, ∃ i, 1 - 1 / (k : ℝ) ≤ ‖T i x - x‖ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨V, i1, i2, i3, C, T, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Expr.exists_maps (Fin k)
  rw [Fintype.card_fin] at h8
  have hle : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1 := by
    intro x hx y hy
    rw [← dist_eq_norm, ← h4]
    refine Metric.dist_le_diam_of_mem ?_ hx hy
    by_contra h
    rw [Metric.diam_eq_zero_of_unbounded h] at h4
    exact zero_ne_one h4
  refine ⟨V, i1, i2, i3, C, T, h1, h2, h3, h4, h5, h6, h7, h8, fun x hx i j hij ↦ ?_, fun x hx ↦ ?_⟩
  · -- the terms for the indices different from `j` add up to `k - 1`
    refine le_antisymm (hle _ (h5 i hx) _ (h5 j hx)) ?_
    have h9 := h8 x hx _ (h5 j hx)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, norm_zero, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)] at h9
    have h10 : ∑ l ∈ (Finset.univ.erase j).erase i, ‖T l x - T j x‖ ≤
        ((Finset.univ.erase j).erase i).card := by
      refine (Finset.sum_le_sum fun l _ ↦ hle _ (h5 l hx) _ (h5 j hx)).trans ?_
      simp
    have h11 : (((Finset.univ.erase j).erase i).card : ℝ) = k - 2 := by
      have h12 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)
      have h13 := Finset.card_erase_add_one (Finset.mem_univ j)
      rw [Finset.card_univ, Fintype.card_fin] at h13
      have h14 : (((Finset.univ.erase j).erase i).card : ℝ) + 2 = k := by
        exact_mod_cast (by omega : ((Finset.univ.erase j).erase i).card + 2 = k)
      linarith
    linarith
  by_contra! h
  have h9 := (h8 x hx x hx).trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ ↦ h i)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_one,
    mul_one_div_cancel hk'.ne'] at h9
  exact lt_irrefl _ h9

/-- Approximate fixed points of a weighted average control the individual displacements. -/
theorem weighted_displacement {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hne : C.Nonempty) (hc : Convex ℝ C) (hd : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1) {k : ℕ}
    (w : Fin k → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    {T : Fin k → V → V} (hT : ∀ i, MapsTo (T i) C C)
    (h : ∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ ≤ ‖x - y‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ∀ i, ‖T i x - x‖ < 1 - w i + ε := by
  let H : V → V := fun x ↦ ∑ i, w i • T i x
  have hH : MapsTo H C C := fun x hx ↦
    hc.sum_mem (fun i _ ↦ hw0 i) hw fun i _ ↦ hT i hx
  have hH' : ∀ x ∈ C, ∀ y ∈ C, ‖H x - H y‖ ≤ ‖x - y‖ := by
    intro x hx y hy
    simp only [H, ← Finset.sum_sub_distrib, ← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖w i • (T i x - T i y)‖ ≤ ∑ i, w i * ‖x - y‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 i)]
          exact mul_le_mul_of_nonneg_left (h i x hx y hy) (hw0 i)
      _ = ‖x - y‖ := by rw [← Finset.sum_mul, hw, one_mul]
  obtain ⟨x, hx, hx'⟩ := exists_approx hne hc hd hH hH' hε
  refine ⟨x, hx, fun i ↦ ?_⟩
  have h1 : ‖T i x - H x‖ ≤ 1 - w i := by
    have h2 : T i x - H x = ∑ j, w j • (T i x - T j x) := by
      simp only [H, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul]
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, smul_zero, norm_zero, zero_add]
    calc ∑ j ∈ Finset.univ.erase i, ‖w j • (T i x - T j x)‖
        ≤ ∑ j ∈ Finset.univ.erase i, w j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 j)]
          exact mul_le_of_le_one_right (hw0 j) (hd _ (hT i hx) _ (hT j hx))
      _ = 1 - w i := by
          rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ i), hw]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (T i x) (H x) x
  linarith

/-- The constant `1 - 1 / k` cannot be improved, even for maps which do not commute. -/
theorem displacement_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hne : C.Nonempty) (hc : Convex ℝ C) (hd : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {T : Fin k → V → V} (hT : ∀ i, MapsTo (T i) C C)
    (h : ∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ ≤ ‖x - y‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ∀ i, ‖T i x - x‖ < 1 - 1 / (k : ℝ) + ε := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : ∑ _i : Fin k, 1 / (k : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hk'.ne']
  exact weighted_displacement hne hc hd (fun _ ↦ 1 / (k : ℝ)) (fun _ ↦ by positivity) hw hT h hε

/-- Strict individual tolerances on a set of diameter at most one. -/
theorem individual_bounds {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hne : C.Nonempty) (hc : Convex ℝ C) (hd : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {T : Fin k → V → V} (hT : ∀ i, MapsTo (T i) C C)
    (h : ∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ ≤ ‖x - y‖)
    (r : Fin k → ℝ) (hr : ∀ i, r i ≤ 1) (hs : (k : ℝ) - 1 < ∑ i, r i) :
    ∃ x ∈ C, ∀ i, ‖T i x - x‖ < r i := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let δ := (∑ i, r i - ((k : ℝ) - 1)) / k
  have hδ : 0 < δ := div_pos (sub_pos.mpr hs) hk'
  let w := fun i ↦ 1 - r i + δ
  have hw : ∑ i, w i = 1 := by
    simp only [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [show (k : ℝ) * δ = ∑ i, r i - ((k : ℝ) - 1) from mul_div_cancel₀ _ hk'.ne']
    ring
  obtain ⟨x, hx, h'⟩ := weighted_displacement hne hc hd w
    (fun i ↦ add_nonneg (sub_nonneg.mpr (hr i)) hδ.le) hw hT h hδ
  refine ⟨x, hx, fun i ↦ ?_⟩
  have hi := h' i
  unfold w at hi
  linarith

end BaillonL1
