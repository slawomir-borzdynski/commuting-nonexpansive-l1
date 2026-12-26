/-
Two commuting maps which strictly decrease all positive distances and have no common approximate
fixed points.  They act on a closed convex set in the `ℓ¹`-sum of countably many copies of
`L¹[0,1]`.
-/
module

public import BaillonL1.OrderMap
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpOrder

@[expose] public section

open MeasureTheory Set unitInterval Filter
open scoped ENNReal

noncomputable section

namespace BaillonL1

/-! ### Admissible families -/

/-- The index set: a level and one of the two components. -/
abbrev J : Type := ℕ × Bool

/-- Passage to the next level. -/
def next (j : J) : J := (j.1 + 1, j.2)

/-- Exchange of the two components. -/
def flip (j : J) : J := (j.1, !j.2)

lemma next_inj : Function.Injective next := by
  rintro ⟨n, b⟩ ⟨m, c⟩ h
  simp only [next, Prod.mk.injEq] at h
  exact Prod.ext (by have := h.1; omega) h.2

lemma flip_flip (j : J) : flip (flip j) = j := by simp [flip]

/-- `flip` as a permutation. -/
def flipEquiv : J ≃ J := ⟨flip, flip, flip_flip, flip_flip⟩

lemma not_range {j : J} (h : j ∉ range next) : j.1 = 0 := by
  rcases j with ⟨n, b⟩
  cases n with
  | zero => rfl
  | succ n => exact absurd ⟨(n, b), rfl⟩ h

/-- Admissible families: `h (n, false) = fₙ` and `h (n, true) = gₙ` are nonnegative functions with
`fₙ + gₙ ≤ 1` and with total mass one. -/
structure Adm (h : J → L1I) : Prop where
  pos : ∀ j, ∀ᵐ t : I, 0 ≤ h j t
  le : ∀ j, ∀ᵐ t : I, h j t + h (flip j) t ≤ 1
  sum : HasSum (fun j ↦ mass (h j)) 1

lemma Adm.mem {h : J → L1I} (H : Adm h) (j : J) : h j ∈ interval := by
  filter_upwards [H.pos j, H.pos (flip j), H.le j] with t a b c
  exact ⟨a, by linarith⟩

lemma Adm.sum_norm {h : J → L1I} (H : Adm h) : HasSum (fun j ↦ ‖h j‖) 1 := by
  simpa only [mass_eq_norm (H.pos _)] using H.sum

lemma Adm.flip {h : J → L1I} (H : Adm h) : Adm (fun j ↦ h (flip j)) where
  pos _ := H.pos _
  le _ := H.le _
  sum := (flipEquiv.hasSum_iff (f := fun j ↦ mass (h j))).2 H.sum

/-- `S` on the first components, `S'` on the second ones. -/
def comp (b : Bool) (f : L1I) : L1I := if b then S' f else S f

/-- One step: every component moves to the next level. -/
def shift (h : J → L1I) : J → L1I
  | (0, _) => 0
  | (n + 1, b) => comp b (h (n, b))

lemma shift_next (h : J → L1I) (j : J) : shift h (next j) = comp j.2 (h j) := rfl

lemma shift_zero (h : J → L1I) {j : J} (hj : j.1 = 0) : shift h j = 0 := by
  rcases j with ⟨n, b⟩
  cases hj; rfl

lemma comp_mem (b : Bool) (f : L1I) : comp b f ∈ interval := by
  cases b
  · exact S_mem f
  · exact S'_mem f

lemma comp_zero (b : Bool) : comp b 0 = 0 := by
  cases b
  · exact S_zero
  · exact S'_zero

lemma comp_dist (b : Bool) {f g : L1I} (hf : f ∈ interval) (hg : g ∈ interval) :
    ‖comp b f - comp b g‖ = ‖f - g‖ := by
  cases b
  · exact S_dist hf hg
  · exact S'_dist hf hg

lemma comp_mass (b : Bool) {f : L1I} (hf : f ∈ interval) : mass (comp b f) = mass f := by
  cases b
  · exact mass_S hf
  · exact mass_S' hf

lemma comp_comp (b c : Bool) (f : L1I) : comp c (comp b f) = S (comp b f) := by
  cases b <;> cases c <;> simp [comp, S'_S, S'_S']

lemma Adm.shift {h : J → L1I} (H : Adm h) : Adm (shift h) where
  pos := by
    rintro ⟨n, b⟩
    cases n with
    | zero => exact nonneg_of_mem zero_mem
    | succ n => exact nonneg_of_mem (comp_mem b _)
  le := by
    rintro ⟨n, b⟩
    cases n with
    | zero =>
      filter_upwards [zero_coe] with t h
      change (0 : L1I) t + (0 : L1I) t ≤ 1
      rw [h]; norm_num
    | succ n =>
      cases b with
      | false => exact S_add_S'_le (H.le (n, false))
      | true =>
        filter_upwards [S_add_S'_le (H.le (n, false))] with t h
        rw [add_comm]; exact h
  sum := by
    refine (next_inj.hasSum_iff fun j hj ↦ ?_).1 ?_
    · rw [shift_zero h (not_range hj), mass_zero]
    · simpa only [Function.comp_def, shift_next, comp_mass _ (H.mem _)] using H.sum

/-- The two orders of composition agree. -/
lemma shift_comm (h : J → L1I) (j : J) :
    shift (fun i ↦ shift h (flip i)) j = shift (shift h) (flip j) := by
  rcases j with ⟨n, b⟩
  match n with
  | 0 => rfl
  | 1 => exact (comp_zero b).trans (comp_zero _).symm
  | n + 2 => exact (comp_comp (!b) b _).trans (comp_comp (!b) (!b) _).symm

/-! ### Weights and the convex set -/

/-- The parameter `ε`. -/
abbrev Eps : Type := Ioo (0 : ℝ) 1

/-- The weights. -/
def wt (e : Eps) (j : J) : ℝ := (1 - e + e * (1 / 2) ^ j.1) / 2

variable (e : Eps)

lemma wt_ge (j : J) : (1 - (e : ℝ)) / 2 ≤ wt e j := by
  have : 0 < (e : ℝ) * (1 / 2) ^ j.1 := mul_pos e.2.1 (by positivity)
  unfold wt; linarith

lemma wt_pos (j : J) : 0 < wt e j := lt_of_lt_of_le (by linarith [e.2.2]) (wt_ge e j)

lemma wt_le (j : J) : wt e j ≤ 1 / 2 := by
  have h : ((1 : ℝ) / 2) ^ j.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have := mul_le_mul_of_nonneg_left h e.2.1.le
  unfold wt; linarith

lemma wt_next (j : J) : wt e (next j) < wt e j := by
  have h : (0 : ℝ) < (1 / 2) ^ j.1 := by positivity
  have := mul_pos e.2.1 h
  simp only [wt, next, pow_succ]; linarith

lemma wt_flip (j : J) : wt e (flip j) = wt e j := rfl

lemma wt_zero (b : Bool) : wt e (0, b) = 1 / 2 := by simp [wt]

/-- The `ℓ¹`-sum of countably many copies of `L¹[0,1]`. -/
abbrev X : Type := lp (fun _ : J ↦ L1I) 1

lemma hasSum_norm (x : X) : HasSum (fun j ↦ ‖x j‖) ‖x‖ := by
  simpa using lp.hasSum_norm (p := 1) (by simp) x

/-- The coordinates of a point, without the weights. -/
def coord (x : X) (j : J) : L1I := (wt e j)⁻¹ • x j

/-- The convex set. -/
def C : Set X := {x | Adm (coord e x)}

lemma summable_of_adm {h : J → L1I} (H : Adm h) : Summable fun j ↦ ‖wt e j • h j‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) H.sum_norm.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (wt_pos e j)]
  nlinarith [wt_le e j, norm_nonneg (h j)]

/-- The point with given coordinates. -/
def pt (h : J → L1I) (H : Adm h) : X :=
  ⟨fun j ↦ wt e j • h j, memℓp_gen (by simpa using summable_of_adm e H)⟩

lemma coord_pt {h : J → L1I} (H : Adm h) : coord e (pt e h H) = h := by
  funext j
  change (wt e j)⁻¹ • wt e j • h j = h j
  rw [inv_smul_smul₀ (wt_pos e j).ne']

lemma pt_mem {h : J → L1I} (H : Adm h) : pt e h H ∈ C e := by
  change Adm _
  rwa [coord_pt]

lemma pt_coord {x : X} (hx : x ∈ C e) : pt e (coord e x) hx = x := by
  refine lp.ext (funext fun j ↦ ?_)
  change wt e j • (wt e j)⁻¹ • x j = x j
  rw [smul_inv_smul₀ (wt_pos e j).ne']

lemma coord_inj {x y : X} (h : coord e x = coord e y) : x = y := by
  refine lp.ext (funext fun j ↦ ?_)
  have := congrArg (wt e j • ·) (congrFun h j)
  simpa only [coord, smul_inv_smul₀ (wt_pos e j).ne'] using this

/-- Distances in terms of coordinates. -/
lemma hasSum_coord (x y : X) :
    HasSum (fun j ↦ wt e j * ‖coord e x j - coord e y j‖) ‖x - y‖ := by
  refine (hasSum_norm (x - y)).congr_fun fun j ↦ ?_
  change _ = ‖x j - y j‖
  rw [coord, coord, ← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (wt_pos e j),
    mul_inv_cancel_left₀ (wt_pos e j).ne']

/-! ### The two maps -/

open Classical in
/-- The first map. -/
def P (x : X) : X := if hx : x ∈ C e then pt e _ (Adm.shift hx) else x

open Classical in
/-- The second map. -/
def Q (x : X) : X := if hx : x ∈ C e then pt e _ (Adm.flip (Adm.shift hx)) else x

variable {e}

lemma P_mem {x : X} (hx : x ∈ C e) : P e x ∈ C e := by
  rw [P, dite_eq_left hx]; exact pt_mem e _

lemma Q_mem {x : X} (hx : x ∈ C e) : Q e x ∈ C e := by
  rw [Q, dite_eq_left hx]; exact pt_mem e _

lemma coord_P {x : X} (hx : x ∈ C e) : coord e (P e x) = shift (coord e x) := by
  rw [P, dite_eq_left hx, coord_pt]

lemma coord_Q {x : X} (hx : x ∈ C e) : coord e (Q e x) = fun j ↦ shift (coord e x) (flip j) := by
  rw [Q, dite_eq_left hx, coord_pt]

/-- The maps commute. -/
theorem P_Q {x : X} (hx : x ∈ C e) : P e (Q e x) = Q e (P e x) := by
  refine coord_inj e ?_
  rw [coord_P (Q_mem hx), coord_Q (P_mem hx), coord_Q hx, coord_P hx]
  exact funext fun j ↦ shift_comm _ j

/-- The first map strictly decreases distances. -/
theorem P_strict {x y : X} (hx : x ∈ C e) (hy : y ∈ C e) (hxy : x ≠ y) :
    ‖P e x - P e y‖ < ‖x - y‖ := by
  have h1 := hasSum_coord e (P e x) (P e y)
  rw [coord_P hx, coord_P hy, ← next_inj.hasSum_iff] at h1
  · have h2 : HasSum (fun j ↦ wt e (next j) * ‖coord e x j - coord e y j‖) ‖P e x - P e y‖ := by
      refine h1.congr_fun fun j ↦ ?_
      rw [Function.comp_apply, shift_next, shift_next, comp_dist _ (Adm.mem hx j) (Adm.mem hy j)]
    obtain ⟨j, hj⟩ : ∃ j, coord e x j ≠ coord e y j := by
      by_contra! h; exact hxy (coord_inj e (funext h))
    refine hasSum_lt (i := j) (fun i ↦ ?_) ?_ h2 (hasSum_coord e x y)
    · exact mul_le_mul_of_nonneg_right (wt_next e i).le (norm_nonneg _)
    · exact mul_lt_mul_of_pos_right (wt_next e j) (norm_pos_iff.2 (sub_ne_zero.2 hj))
  · intro j hj
    rw [shift_zero _ (not_range hj), shift_zero _ (not_range hj)]; simp

lemma Q_dist {x y : X} (hx : x ∈ C e) (hy : y ∈ C e) : ‖Q e x - Q e y‖ = ‖P e x - P e y‖ := by
  have h1 := hasSum_coord e (Q e x) (Q e y)
  have h2 := hasSum_coord e (P e x) (P e y)
  rw [coord_Q hx, coord_Q hy] at h1
  rw [coord_P hx, coord_P hy, ← flipEquiv.hasSum_iff] at h2
  exact h1.unique h2

/-- The second map strictly decreases distances. -/
theorem Q_strict {x y : X} (hx : x ∈ C e) (hy : y ∈ C e) (hxy : x ≠ y) :
    ‖Q e x - Q e y‖ < ‖x - y‖ := Q_dist hx hy ▸ P_strict hx hy hxy

lemma comp_gap {h : J → L1I} (H : Adm h) (j : J) :
    ‖comp j.2 (h j) - comp (!j.2) (h (flip j))‖ = mass (h j) + mass (h (flip j)) := by
  rcases j with ⟨n, b⟩
  cases b with
  | false => exact S_sub_S'_norm (H.mem _) (H.mem _) (H.le (n, false))
  | true =>
    rw [norm_sub_rev, add_comm]
    exact S_sub_S'_norm (H.mem _) (H.mem _) (H.le (n, false))

/-- The images of a point under the two maps are far apart. -/
theorem P_Q_gap {x : X} (hx : x ∈ C e) : 1 - (e : ℝ) ≤ ‖P e x - Q e x‖ := by
  have h1 := hasSum_coord e (P e x) (Q e x)
  rw [coord_P hx, coord_Q hx, ← next_inj.hasSum_iff] at h1
  · have H : Adm (coord e x) := hx
    have h2 : HasSum (fun j ↦ (1 - (e : ℝ)) / 2 * (mass (coord e x j) + mass (coord e x (flip j))))
        ((1 - (e : ℝ)) / 2 * (1 + 1)) := (H.sum.add H.flip.sum).mul_left _
    have h3 := hasSum_le (fun j ↦ ?_) h2 h1
    · linarith
    · change _ ≤ wt e (next j) * ‖comp j.2 (coord e x j) - comp (!j.2) (coord e x (flip j))‖
      rw [comp_gap H]
      refine mul_le_mul_of_nonneg_right (wt_ge e _) ?_
      rw [mass_eq_norm (H.pos _), mass_eq_norm (H.pos _)]; positivity
  · intro j hj
    beta_reduce
    rw [shift_zero _ (not_range hj), shift_zero _ (not_range (j := flip j) ?_)]
    · simp
    · rintro ⟨i, hi⟩
      exact hj ⟨flip i, by rw [← flip_flip j, ← hi]; rfl⟩

/-! ### Properties of the convex set -/

lemma continuous_coord (j : J) : Continuous fun x : X ↦ coord e x j := by
  have h : Continuous fun x : X ↦ x j := (lp.lipschitzWith_one_eval 1 j).continuous
  exact h.const_smul (wt e j)⁻¹

lemma nonneg_iff {f : L1I} : (∀ᵐ t : I, 0 ≤ f t) ↔ 0 ≤ f := Lp.coeFn_nonneg f

lemma add_le_iff {f g : L1I} : (∀ᵐ t : I, f t + g t ≤ 1) ↔ f + g ≤ one := by
  rw [← Lp.coeFn_le]
  refine eventually_congr ?_
  filter_upwards [Lp.coeFn_add f g, one_coe] with t a b
  rw [a, b]; rfl

lemma norm_coord_le (x : X) (j : J) : ‖coord e x j‖ ≤ 2 / (1 - e) * ‖x j‖ := by
  have h1 : 0 < 1 - (e : ℝ) := by linarith [e.2.2]
  rw [coord, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (wt_pos e j)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_le_comm₀ (wt_pos e j) (by positivity), inv_div]
  exact wt_ge e j

lemma summable_mass (x : X) : Summable fun j ↦ mass (coord e x j) := by
  refine Summable.of_norm_bounded ((hasSum_norm x).summable.mul_left (2 / (1 - (e : ℝ)))) fun j ↦ ?_
  exact (abs_mass_le _).trans (norm_coord_le x j)

/-- The total mass as a bounded linear functional. -/
def total (e : Eps) : X →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun x ↦ ∑' j, mass (coord e x j)
    map_add' := fun x y ↦ by
      rw [← (summable_mass x).tsum_add (summable_mass y)]
      refine tsum_congr fun j ↦ ?_
      rw [← mass_add]; congr 1
      exact smul_add _ _ _
    map_smul' := fun c x ↦ by
      rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [← mass_smul]; congr 1
      exact smul_comm (wt e j)⁻¹ c (x j) }
  (2 / (1 - (e : ℝ))) fun x ↦ by
    have h := (hasSum_norm x).mul_left (2 / (1 - (e : ℝ)))
    refine (norm_tsum_le_tsum_norm (summable_mass x).norm).trans ?_
    rw [← h.tsum_eq]
    exact (summable_mass x).norm.tsum_le_tsum
      (fun j ↦ (abs_mass_le _).trans (norm_coord_le x j)) h.summable

lemma mem_C_iff {x : X} : x ∈ C e ↔
    (∀ j, 0 ≤ coord e x j) ∧ (∀ j, coord e x j + coord e x (flip j) ≤ one) ∧ total e x = 1 := by
  constructor
  · intro H
    have H : Adm (coord e x) := H
    exact ⟨fun j ↦ nonneg_iff.1 (H.pos j), fun j ↦ add_le_iff.1 (H.le j), H.sum.tsum_eq⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun j ↦ nonneg_iff.2 (h1 j), fun j ↦ add_le_iff.2 (h2 j),
      h3 ▸ (summable_mass x).hasSum⟩

theorem isClosed_C : IsClosed (C e) := by
  have : C e = (⋂ j, {x | 0 ≤ coord e x j}) ∩
      ((⋂ j, {x | coord e x j + coord e x (flip j) ≤ one}) ∩ {x | total e x = 1}) := by
    ext x; simp only [mem_C_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [this]
  refine (isClosed_iInter fun j ↦ ?_).inter ((isClosed_iInter fun j ↦ ?_).inter ?_)
  · exact isClosed_le continuous_const (continuous_coord j)
  · exact isClosed_le ((continuous_coord j).add (continuous_coord _)) continuous_const
  · exact isClosed_eq (total e).continuous continuous_const

theorem convex_C : Convex ℝ (C e) := by
  intro x hx y hy a b ha hb hab
  have hc : ∀ j, coord e (a • x + b • y) j = a • coord e x j + b • coord e y j := by
    intro j
    change (wt e j)⁻¹ • (a • x j + b • y j) = _
    rw [smul_add, smul_comm _ a, smul_comm _ b]; rfl
  have Hx : Adm (coord e x) := hx
  have Hy : Adm (coord e y) := hy
  have hv : ∀ j, ∀ᵐ t : I, coord e (a • x + b • y) j t = a * coord e x j t + b * coord e y j t := by
    intro j
    rw [hc]
    filter_upwards [Lp.coeFn_add (a • coord e x j) (b • coord e y j),
      Lp.coeFn_smul a (coord e x j), Lp.coeFn_smul b (coord e y j)] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]; rfl
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · filter_upwards [hv j, Hx.pos j, Hy.pos j] with t h1 h2 h3
    rw [h1]; positivity
  · filter_upwards [hv j, hv (flip j), Hx.le j, Hy.le j] with t h1 h2 h3 h4
    rw [h1, h2]
    nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left h4 hb]
  · have := (Hx.sum.mul_left a).add (Hy.sum.mul_left b)
    rw [mul_one, mul_one, hab] at this
    refine this.congr_fun fun j ↦ ?_
    rw [hc, mass_add, mass_smul, mass_smul]

lemma dist_le_one {x y : X} (hx : x ∈ C e) (hy : y ∈ C e) : dist x y ≤ 1 := by
  have Hx : Adm (coord e x) := hx
  have Hy : Adm (coord e y) := hy
  rw [dist_eq_norm]
  have h := hasSum_le (fun j ↦ ?_) (hasSum_coord e x y)
    ((Hx.sum_norm.add Hy.sum_norm).mul_left (1 / 2))
  · linarith
  · have h1 := norm_sub_le (coord e x j) (coord e y j)
    exact mul_le_mul (wt_le e j) h1 (norm_nonneg _) (by norm_num)

/-- The two families concentrated at one component of the level zero. -/
def corner (b : Bool) (j : J) : L1I := if j = (0, b) then one else 0

lemma adm_corner (b : Bool) : Adm (corner b) where
  pos j := by
    unfold corner; split
    · exact nonneg_of_mem one_mem
    · exact nonneg_of_mem zero_mem
  le j := by
    unfold corner
    by_cases h : j = (0, b)
    · have : flip j ≠ (0, b) := by subst h; cases b <;> simp [flip]
      rw [ite_eq_left h, ite_eq_right this]
      filter_upwards [one_coe, zero_coe] with t h1 h2
      rw [h1, h2]; norm_num
    · rw [ite_eq_right h]
      split
      · filter_upwards [one_coe, zero_coe] with t h1 h2
        rw [h1, h2]; norm_num
      · filter_upwards [zero_coe] with t h1
        rw [h1]; norm_num
  sum := by
    have := hasSum_ite_eq ((0, b) : J) (1 : ℝ)
    refine this.congr_fun fun j ↦ ?_
    unfold corner; split
    · exact mass_one
    · exact mass_zero

/-- Two points at distance one. -/
def vertex (e : Eps) (b : Bool) : X := pt e (corner b) (adm_corner b)

lemma vertex_mem (b : Bool) : vertex e b ∈ C e := pt_mem e _

lemma norm_one' : ‖one‖ = 1 := by rw [← mass_eq_norm (nonneg_of_mem one_mem), mass_one]

lemma dist_vertex : 1 ≤ dist (vertex e false) (vertex e true) := by
  have h := hasSum_coord e (vertex e false) (vertex e true)
  rw [vertex, vertex, coord_pt, coord_pt] at h
  have := sum_le_hasSum {((0, false) : J), ((0, true) : J)}
    (fun j _ ↦ mul_nonneg (wt_pos e j).le (norm_nonneg _)) h
  rw [Finset.sum_pair (by simp), wt_zero, wt_zero] at this
  simp only [corner] at this
  rw [dist_eq_norm]
  norm_num [norm_one'] at this
  exact this

theorem diam_C : Metric.diam (C e) = 1 := by
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦
    dist_le_one hx hy) ?_
  refine dist_vertex.trans (Metric.dist_le_diam_of_mem ?_ (vertex_mem _) (vertex_mem _))
  exact Metric.isBounded_iff.2 ⟨1, fun x hx y hy ↦ dist_le_one hx hy⟩

end BaillonL1
