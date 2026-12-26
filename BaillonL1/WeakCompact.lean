/-
The order interval `0 ≤ f ≤ 1` in `L¹[0,1]` is weakly compact.
-/
module

public import BaillonL1.Statements
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set unitInterval Filter
open scoped ENNReal

noncomputable section

namespace BaillonL1

/-- The Hilbert space `L²[0,1]`. -/
abbrev L2I : Type := Lp ℝ 2 (volume : Measure I)

lemma memLp_one (h : L2I) : MemLp h 1 (volume : Measure I) :=
  (Lp.memLp h).mono_exponent (by norm_num)

/-- The inclusion of `L²[0,1]` into `L¹[0,1]`. -/
def incl : L2I →L[ℝ] L1I := LinearMap.mkContinuous
  { toFun := fun h ↦ (memLp_one h).toLp h
    map_add' := fun g h ↦ by
      rw [← MemLp.toLp_add]
      exact (MemLp.toLp_eq_toLp_iff _ _).2 (Lp.coeFn_add g h)
    map_smul' := fun c h ↦ by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      exact (MemLp.toLp_eq_toLp_iff _ _).2 (Lp.coeFn_smul c h) }
  1 fun h ↦ by
    change ‖(memLp_one h).toLp h‖ ≤ 1 * ‖h‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top h)
      (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num))

lemma exists_incl {f : L1I} (hf : f ∈ interval) : ∃ h : L2I, ‖h‖ ≤ 1 ∧ incl h = f := by
  have hb : ∀ᵐ t : I, ‖f t‖ ≤ 1 := by
    filter_upwards [hf] with t ht
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hm : MemLp f 2 (volume : Measure I) := MemLp.of_bound (Lp.aestronglyMeasurable f) 1 hb
  refine ⟨hm.toLp f, ?_, ?_⟩
  · have := Lp.norm_le_of_ae_bound (f := hm.toLp f) zero_le_one
      (by filter_upwards [hm.coeFn_toLp, hb] with t h1 h2; rwa [h1])
    have hu : measureUnivNNReal (volume : Measure I) = 1 := by simp [measureUnivNNReal]
    rwa [hu, NNReal.coe_one, Real.one_rpow, one_mul] at this
  · refine Lp.ext ?_
    filter_upwards [(memLp_one (hm.toLp f)).coeFn_toLp, hm.coeFn_toLp] with t h1 h2
    exact h1.trans h2

/-- Functionals on `L²[0,1]` as points of `L¹[0,1]`. -/
def repr (φ : WeakDual ℝ L2I) : WeakSpace ℝ L1I :=
  toWeakSpace ℝ L1I (incl ((InnerProductSpace.toDual ℝ L2I).symm (WeakDual.toStrongDual φ)))

lemma continuous_repr : Continuous repr := by
  refine WeakBilin.continuous_of_continuous_eval _ fun l ↦ ?_
  let h : L2I := (InnerProductSpace.toDual ℝ L2I).symm (l.comp incl)
  have : (fun φ ↦ l (incl ((InnerProductSpace.toDual ℝ L2I).symm (WeakDual.toStrongDual φ))))
      = fun φ : WeakDual ℝ L2I ↦ φ h := by
    funext φ
    have h1 : l (incl ((InnerProductSpace.toDual ℝ L2I).symm (WeakDual.toStrongDual φ))) =
        inner ℝ h ((InnerProductSpace.toDual ℝ L2I).symm (WeakDual.toStrongDual φ)) :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := l.comp incl)).symm
    rw [h1, real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl
  exact this ▸ WeakDual.eval_continuous h

/-- The order interval is weakly compact. -/
theorem isCompact_interval : IsCompact (toWeakSpace ℝ L1I '' interval) := by
  have hc : IsClosed (toWeakSpace ℝ L1I '' interval) := by
    rw [← isClosed_interval.closure_eq, convex_interval.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hk := ((WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := L2I) 0 1).inter_right
    (hc.preimage continuous_repr)).image continuous_repr
  convert hk using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨h, h1, h2⟩ := exists_incl hf
    have h3 : repr (StrongDual.toWeakDual (InnerProductSpace.toDual ℝ L2I h)) =
        toWeakSpace ℝ L1I f := by
      rw [← h2]
      exact congrArg (fun z ↦ toWeakSpace ℝ L1I (incl z))
        ((InnerProductSpace.toDual ℝ L2I).symm_apply_apply h)
    refine ⟨_, ⟨?_, ?_⟩, h3⟩
    · change InnerProductSpace.toDual ℝ L2I h ∈ Metric.closedBall 0 1
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]; exact h1
    · rw [mem_preimage, h3]; exact mem_image_of_mem _ hf
  · rintro _ ⟨φ, ⟨-, h⟩, rfl⟩
    exact h

end BaillonL1
