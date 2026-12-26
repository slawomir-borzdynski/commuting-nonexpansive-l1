/-
The statements of the main theorems, without proofs.
The proofs are in `BaillonL1/Main.lean`, see `Solution.lean`.
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Commuting nonexpansive maps in `L¹` without common approximate fixed points

Let `C` be a bounded closed convex subset of a Banach space.  Each nonexpansive map `T : C → C`
satisfies `inf ‖T x - x‖ = 0`.  Baillon asked whether two commuting nonexpansive maps `S, T : C → C`
must satisfy `inf max (‖S x - x‖, ‖T x - x‖) = 0`.  P. Graham gave a negative answer.

The statements below use only definitions from Mathlib.  All maps are functions on the whole space,
and only their values on the convex set matter.  Commutativity is required at the points of this set.

* `theorem_1_1`: the answer is negative for a weakly compact set in `L¹[0,1]`.
* `theorem_1_1_for` includes the two formulas for every measure-preserving parametrization.
* `theorem_1_2`: the answer is negative in `L¹[0,1]` even if both maps strictly decrease all positive
  distances.  This answers a question of Kirk.
* `theorem_1_3` and `theorem_1_3_optimal`: for `k` commuting maps on a set of diameter one the best
  constant is `1 - 1 / k`.
* Corollary 1.4 gives the exact condition for unequal strict tolerances.
-/

public section

open MeasureTheory Set unitInterval

namespace BaillonL1

/-- **Theorem 1.1.**  Let `K` be the set of all `f` in `L¹[0,1]` with `0 ≤ f ≤ 1` almost everywhere.
It is convex, weakly compact and has diameter one.  There are two commuting isometric embeddings
`S, T : K → K` with `‖S f - T f‖ = 1` for all `f` in `K`.  Hence one of the displacements
`‖S f - f‖` and `‖T f - f‖` is always at least `1 / 2`, and this bound is attained. -/
theorem theorem_1_1 : ∃ S T : Lp ℝ 1 (volume : Measure I) → Lp ℝ 1 (volume : Measure I),
    let K := {f : Lp ℝ 1 (volume : Measure I) | ∀ᵐ t, 0 ≤ f t ∧ f t ≤ 1}
    Convex ℝ K ∧ IsCompact (toWeakSpace ℝ (Lp ℝ 1 (volume : Measure I)) '' K) ∧
      Metric.diam K = 1 ∧ MapsTo S K K ∧ MapsTo T K K ∧
      (∀ f ∈ K, ∀ g ∈ K, ‖S f - S g‖ = ‖f - g‖) ∧ (∀ f ∈ K, ∀ g ∈ K, ‖T f - T g‖ = ‖f - g‖) ∧
      (∀ f ∈ K, S (T f) = T (S f)) ∧ (∀ f ∈ K, ‖S f - T f‖ = 1) ∧
      (∀ f ∈ K, 1 / 2 ≤ max ‖S f - f‖ ‖T f - f‖) ∧
      ∃ f ∈ K, max ‖S f - f‖ ‖T f - f‖ = 1 / 2 := by
  sorry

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
  sorry

/-- **Theorem 1.2.**  For each `0 < ε < 1` there are a nonempty closed convex set `C` of diameter one
in `L¹[0,1]` and two commuting maps `P, Q : C → C` which strictly decrease all positive distances and
satisfy `‖P x - Q x‖ ≥ 1 - ε` for all `x` in `C`.  Hence one of the displacements `‖P x - x‖` and
`‖Q x - x‖` is always at least `(1 - ε) / 2`. -/
theorem theorem_1_2 (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (C : Set (Lp ℝ 1 (volume : Measure I)))
      (P Q : Lp ℝ 1 (volume : Measure I) → Lp ℝ 1 (volume : Measure I)),
      C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧ Metric.diam C = 1 ∧ MapsTo P C C ∧ MapsTo Q C C ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ‖P x - P y‖ < ‖x - y‖) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ‖Q x - Q y‖ < ‖x - y‖) ∧
      (∀ x ∈ C, P (Q x) = Q (P x)) ∧ (∀ x ∈ C, 1 - ε ≤ ‖P x - Q x‖) ∧
      ∀ x ∈ C, (1 - ε) / 2 ≤ max ‖P x - x‖ ‖Q x - x‖ := by
  sorry

/-- **Theorem 1.3**, existence.  For each `k ≥ 1` there are a Banach space, a nonempty closed convex
subset `C` of diameter one and commuting isometric embeddings `T₁, …, Tₖ : C → C` such that
`∑ᵢ ‖Tᵢ x - y‖ ≥ k - 1` for all `x, y` in `C`.  In particular, `‖Tᵢ x - Tⱼ x‖ = 1` for `i ≠ j`, and
for each `x` in `C` one of the displacements `‖Tᵢ x - x‖` is at least `1 - 1 / k`. -/
theorem theorem_1_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (C : Set V) (T : Fin k → V → V), C.Nonempty ∧ Convex ℝ C ∧ IsClosed C ∧
      Metric.diam C = 1 ∧ (∀ i, MapsTo (T i) C C) ∧
      (∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ = ‖x - y‖) ∧
      (∀ i j, ∀ x ∈ C, T i (T j x) = T j (T i x)) ∧
      (∀ x ∈ C, ∀ y ∈ C, (k : ℝ) - 1 ≤ ∑ i, ‖T i x - y‖) ∧
      (∀ x ∈ C, ∀ i j, i ≠ j → ‖T i x - T j x‖ = 1) ∧
      ∀ x ∈ C, ∃ i, 1 - 1 / (k : ℝ) ≤ ‖T i x - x‖ := by
  sorry

/-- **Theorem 1.3**, optimality of the constant.  Let `T₁, …, Tₖ` be nonexpansive self-maps of a
nonempty convex set `C` whose points are at distance at most one from each other.  Then for each
`ε > 0` there is a point `x` in `C` with `‖Tᵢ x - x‖ < 1 - 1 / k + ε` for all `i`.  The maps are not
assumed to commute, and the space is not assumed to be complete. -/
theorem theorem_1_3_optimal {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V}
    (hne : C.Nonempty) (hc : Convex ℝ C) (hd : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    {T : Fin k → V → V} (hT : ∀ i, MapsTo (T i) C C)
    (h : ∀ i, ∀ x ∈ C, ∀ y ∈ C, ‖T i x - T i y‖ ≤ ‖x - y‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ C, ∀ i, ‖T i x - x‖ < 1 - 1 / (k : ℝ) + ε := by
  sorry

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
  sorry

end BaillonL1
