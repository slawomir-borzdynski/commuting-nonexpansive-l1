/-
The results of the paper *Commuting nonexpansive maps in L₁ without common approximate fixed points*.
The names of the theorems follow the numbering in the paper.
-/
module

public import BaillonL1.MoreMaps
public import BaillonL1.Ultrapower
public import BaillonL1.WeakCompact

@[expose] public section

open MeasureTheory Set unitInterval Filter

namespace BaillonL1

/-- **Theorem 1.1**, stated without auxiliary definitions.  On the order interval `0 ≤ f ≤ 1` of
`L¹[0,1]`, a weakly compact convex set of diameter one, there are two commuting isometric embeddings
whose values at each point are at distance one. -/
theorem theorem_1_1 : ∃ S T : Lp ℝ 1 (volume : Measure I) → Lp ℝ 1 (volume : Measure I),
    let K := {f : Lp ℝ 1 (volume : Measure I) | ∀ᵐ t, 0 ≤ f t ∧ f t ≤ 1}
    Convex ℝ K ∧ IsCompact (toWeakSpace ℝ (Lp ℝ 1 (volume : Measure I)) '' K) ∧
      Metric.diam K = 1 ∧ MapsTo S K K ∧ MapsTo T K K ∧
      (∀ f ∈ K, ∀ g ∈ K, ‖S f - S g‖ = ‖f - g‖) ∧ (∀ f ∈ K, ∀ g ∈ K, ‖T f - T g‖ = ‖f - g‖) ∧
      (∀ f ∈ K, S (T f) = T (S f)) ∧ (∀ f ∈ K, ‖S f - T f‖ = 1) ∧
      (∀ f ∈ K, 1 / 2 ≤ max ‖S f - f‖ ‖T f - f‖) ∧
      ∃ f ∈ K, max ‖S f - f‖ ‖T f - f‖ = 1 / 2 := by
  obtain ⟨-, h1, -, h2, h3, h4, h5, h6, h7, h8⟩ := baillon
  exact ⟨S, T, h1, isCompact_interval, h2, h3, h4, h5, h6, h7, h8,
    fun f _ ↦ baillon_displacement f, half, half_mem, by
      rw [displacement_half.1, displacement_half.2, max_self]⟩

/-- **Theorem 1.1 with the formulas.** Every parametrization carrying Lebesgue measure
to the product measure gives the pair in the paper. -/
theorem theorem_1_1_for (θ : I → I × I) (hθ : MeasurePreserving θ volume (volume.prod volume)) :
    ∃ S T : Lp ℝ 1 (volume : Measure I) → Lp ℝ 1 (volume : Measure I),
    let K := {f : Lp ℝ 1 (volume : Measure I) | ∀ᵐ t, 0 ≤ f t ∧ f t ≤ 1}
    (∀ f ∈ K, ∀ᵐ t : I, S f t = (if ((θ t).2 : ℝ) ≤ f (θ t).1 then 1 else 0) ∧
      T f t = 1 - S f t) ∧
    Convex ℝ K ∧ IsCompact (toWeakSpace ℝ (Lp ℝ 1 (volume : Measure I)) '' K) ∧
      Metric.diam K = 1 ∧ MapsTo S K K ∧ MapsTo T K K ∧
      (∀ f ∈ K, ∀ g ∈ K, ‖S f - S g‖ = ‖f - g‖) ∧ (∀ f ∈ K, ∀ g ∈ K, ‖T f - T g‖ = ‖f - g‖) ∧
      (∀ f ∈ K, S (T f) = T (S f)) ∧ (∀ f ∈ K, ‖S f - T f‖ = 1) ∧
      (∀ f ∈ K, 1 / 2 ≤ max ‖S f - f‖ ‖T f - f‖) ∧
      ∃ f ∈ K, (∀ᵐ t, f t = 1 / 2) ∧ ‖S f - f‖ = 1 / 2 ∧ ‖T f - f‖ = 1 / 2 := by
  let q : Parametrization := ⟨θ, hθ⟩
  refine ⟨q.S, q.T, ?_, convex_interval, isCompact_interval, diam_interval,
    q.nonexp_S.maps, q.nonexp_T.maps, fun _ hf _ hg ↦ q.S_norm hf hg,
    fun _ hf _ hg ↦ q.T_norm hf hg, fun f _ ↦ q.S_one_sub f, fun f _ ↦ q.gap f, ?_,
    half, half_mem, ?_, q.displacement_half⟩
  · intro f _
    filter_upwards [q.S_coe f, sub_coe one (q.S f), one_coe] with t hs ht ho
    refine ⟨?_, ht.trans (by rw [ho])⟩
    rw [hs]
    simp only [Set.indicator, Parametrization.region, mem_ofPred_eq, q]; congr
  · intro f _
    have h := norm_sub_le_norm_sub_add_norm_sub (q.S f) f (q.T f)
    rw [q.gap, norm_sub_rev f] at h
    linarith [le_max_left ‖q.S f - f‖ ‖q.T f - f‖, le_max_right ‖q.S f - f‖ ‖q.T f - f‖]
  · filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) one, one_coe] with t h₁ h₂
    rw [half, h₁, Pi.smul_apply, h₂]
    norm_num

/-- **Theorem 1.2.**  Two commuting self-maps of a closed convex set of diameter one in `L¹[0,1]`
which strictly decrease all positive distances and have no common approximate fixed points. -/
theorem theorem_1_2 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (C : Set (Lp ℝ 1 (volume : Measure I)))
      (P Q : Lp ℝ 1 (volume : Measure I) → Lp ℝ 1 (volume : Measure I)),
      C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧ Metric.diam C = 1 ∧ MapsTo P C C ∧ MapsTo Q C C ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ‖P x - P y‖ < ‖x - y‖) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ‖Q x - Q y‖ < ‖x - y‖) ∧
      (∀ x ∈ C, P (Q x) = Q (P x)) ∧ (∀ x ∈ C, 1 - ε ≤ ‖P x - Q x‖) ∧
      ∀ x ∈ C, (1 - ε) / 2 ≤ max ‖P x - x‖ ‖Q x - x‖ := by
  obtain ⟨C, P, Q, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := kirk ε h0 h1
  refine ⟨C, P, Q, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, fun x hx ↦ ?_⟩
  have h := norm_sub_le_norm_sub_add_norm_sub (P x) x (Q x)
  rw [norm_sub_rev x] at h
  have := h11 x hx
  linarith [le_max_left ‖P x - x‖ ‖Q x - x‖, le_max_right ‖P x - x‖ ‖Q x - x‖]

/-- **Theorem 1.3**, existence. -/
theorem theorem_1_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (C : Set V) (T : Fin k → V → V), C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      Metric.diam C = 1 ∧ (∀ i, MapsTo (T i) C C) ∧
      (∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ = ‖x - y‖) ∧
      (∀ i j, ∀ x ∈ C, T i (T j x) = T j (T i x)) ∧
      (∀ x ∈ C, ∀ y ∈ C, (k : ℝ) - 1 ≤ ∑ i, ‖T i x - y‖) ∧
      (∀ x ∈ C, ∀ i j, i ≠ j → ‖T i x - T j x‖ = 1) ∧
      ∀ x ∈ C, ∃ i, 1 - 1 / (k : ℝ) ≤ ‖T i x - x‖ :=
  many_maps k hk

/-- **Theorem 1.3**, optimality of the constant. -/
theorem theorem_1_3_optimal {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hne : C.Nonempty) (hc : Convex ℝ C) (hd : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {T : Fin k → V → V} (hT : ∀ i, MapsTo (T i) C C)
    (h : ∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ ≤ ‖x - y‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ∀ i, ‖T i x - x‖ < 1 - 1 / (k : ℝ) + ε :=
  displacement_le hne hc hd hk hT h hε

/-- **Corollary 1.4.** For strict individual tolerances at most one, the sum condition
suffices without commutativity. One family of commuting isometries witnesses its necessity
simultaneously for all tolerances. -/
theorem corollary_1_4 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (C : Set V) (T : Fin k → V → V), C.Nonempty → Convex ℝ C →
      (∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1) → (∀ i, MapsTo (T i) C C) →
      (∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ ≤ ‖x - y‖) →
      ∀ r : Fin k → ℝ, (∀ i, r i ≤ 1) → (k : ℝ) - 1 < ∑ i, r i →
        ∃ x ∈ C, ∀ i, ‖T i x - x‖ < r i) ∧
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (C : Set V) (T : Fin k → V → V), C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      Metric.diam C = 1 ∧ (∀ i, MapsTo (T i) C C) ∧
      (∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ = ‖x - y‖) ∧
      (∀ i j, ∀ x ∈ C, T i (T j x) = T j (T i x)) ∧
      ∀ r : Fin k → ℝ, (∃ x ∈ C, ∀ i, ‖T i x - x‖ < r i) → (k : ℝ) - 1 < ∑ i, r i := by
  constructor
  · intro V _ _ C T hn hc hd hm he
    exact individual_bounds hn hc hd hk hm he
  obtain ⟨V, i₁, i₂, i₃, C, T, hn, hc, hcl, hd, hm, he, hcom, hs, -⟩ := theorem_1_3 k hk
  refine ⟨V, i₁, i₂, i₃, C, T, hn, hc, hcl, hd, hm, he, hcom, ?_⟩
  rintro r ⟨x, hx, hr⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact (hs x hx x hx).trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ ↦ hr i)

/-- **Corollary 4.1.**  The fixed point sets of the maps induced by `S` and `T` in an ultrapower are
nonempty and are not nonexpansive retracts of the ultrapower of the order interval. -/
theorem corollary_4_1 (𝒰 : Ultrafilter ℕ) (hU : (𝒰 : Filter ℕ) ≤ cofinite)
    (q : Parametrization := chosen) :
    ((fixSet 𝒰 interval q.S).Nonempty ∧
      ¬ ∃ R, Retraction (pow 𝒰 interval) (fixSet 𝒰 interval q.S) R) ∧
    ((fixSet 𝒰 interval q.T).Nonempty ∧
      ¬ ∃ R, Retraction (pow 𝒰 interval) (fixSet 𝒰 interval q.T) R) :=
  q.wisnicki 𝒰 hU

/-- **Corollary 4.2.** Any Lipschitz retraction onto either fixed point set has
Lipschitz constant at least three. No existence of such a retraction is asserted. -/
theorem corollary_4_2 (𝒰 : Ultrafilter ℕ) (R : Ultra 𝒰 L1I → Ultra 𝒰 L1I) (L : ℝ)
    (q : Parametrization := chosen) :
    (LipRetraction (pow 𝒰 interval) (fixSet 𝒰 interval q.S) R L →
      3 ≤ L) ∧
    (LipRetraction (pow 𝒰 interval) (fixSet 𝒰 interval q.T) R L →
      3 ≤ L) := by
  constructor
  · exact retraction_lower_bound body_interval q.nonexp_S q.nonexp_T (fun f _ ↦ q.S_one_sub f)
      (fun f _ ↦ (q.gap f).ge) half_mem half_radius
  · exact retraction_lower_bound body_interval q.nonexp_T q.nonexp_S (fun f _ ↦ (q.S_one_sub f).symm)
      (fun f _ ↦ by rw [norm_sub_rev]; exact (q.gap f).ge) half_mem half_radius

end BaillonL1
