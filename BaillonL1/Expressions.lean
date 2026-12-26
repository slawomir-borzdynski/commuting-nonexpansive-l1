/-
Formal expressions in one symbol, finitely many commuting operations and convex combinations, and
an invariant distance on them.

The distance is a supremum over a compact set of test functions, which is obtained as a decreasing
intersection.  This way to organize the construction is taken from the formalization of the case of
two maps by P. Graham.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter Topology

noncomputable section

namespace BaillonL1

/-- Formal expressions, before the identification of `T i (T j x)` with `T j (T i x)`. -/
inductive Expr (ι : Type) where
  | base
  | u (i : ι) (x : Expr ι)
  | mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (x y : Expr ι)

namespace Expr

variable {ι : Type}

instance : Inhabited (Expr ι) := ⟨base⟩

/-- All functions with values in the unit interval. -/
def cube : Set (Expr ι → ℝ) := {f | ∀ x, f x ∈ Icc (0 : ℝ) 1}

lemma isCompact_cube : IsCompact (cube : Set (Expr ι → ℝ)) :=
  isCompact_pi_infinite fun _ ↦ isCompact_Icc

/-- The distance given by a set of test functions. -/
def dst (P : Set (Expr ι → ℝ)) (x y : Expr ι) : ℝ := ⨆ f : P, |f.1 x - f.1 y|

section Distance

variable {P Q : Set (Expr ι → ℝ)}

lemma abs_sub_le_one {f : Expr ι → ℝ} (hf : f ∈ cube) (x y : Expr ι) : |f x - f y| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [(hf x).1, (hf x).2, (hf y).1, (hf y).2]

lemma le_dst (hP : P ⊆ cube) {f : Expr ι → ℝ} (hf : f ∈ P) (x y : Expr ι) :
    |f x - f y| ≤ dst P x y :=
  le_ciSup (f := fun f : P ↦ |f.1 x - f.1 y|)
    ⟨1, by rintro _ ⟨g, rfl⟩; exact abs_sub_le_one (hP g.2) x y⟩ ⟨f, hf⟩

lemma dst_le {x y : Expr ι} {r : ℝ} (hr : 0 ≤ r) (h : ∀ f ∈ P, |f x - f y| ≤ r) : dst P x y ≤ r :=
  Real.iSup_le (fun f ↦ h _ f.2) hr

lemma dst_nonneg (x y : Expr ι) : 0 ≤ dst P x y := Real.iSup_nonneg fun _ ↦ abs_nonneg _

lemma dst_le_one (hP : P ⊆ cube) (x y : Expr ι) : dst P x y ≤ 1 :=
  dst_le zero_le_one fun _ hf ↦ abs_sub_le_one (hP hf) x y

@[simp] lemma dst_self (x : Expr ι) : dst P x x = 0 :=
  le_antisymm (dst_le le_rfl fun f _ ↦ by simp) (dst_nonneg _ _)

lemma dst_comm (x y : Expr ι) : dst P x y = dst P y x := by
  simp only [dst, abs_sub_comm]

lemma dst_triangle (hP : P ⊆ cube) (x y z : Expr ι) : dst P x z ≤ dst P x y + dst P y z :=
  dst_le (add_nonneg (dst_nonneg _ _) (dst_nonneg _ _)) fun f hf ↦
    (abs_sub_le (f x) (f y) (f z)).trans (add_le_add (le_dst hP hf x y) (le_dst hP hf y z))

lemma dst_mono (hQ : Q ⊆ cube) (h : P ⊆ Q) (x y : Expr ι) : dst P x y ≤ dst Q x y :=
  dst_le (dst_nonneg _ _) fun _ hf ↦ le_dst hQ (h hf) x y

end Distance

/-- The test functions for the next distance. -/
def step (P : Set (Expr ι → ℝ)) : Set (Expr ι → ℝ) :=
  {f | f ∈ cube ∧ (∀ a b ha hb h x y, f (mix a b ha hb h x y) = a * f x + b * f y) ∧
    (∀ i j x, f (u i (u j x)) = f (u j (u i x))) ∧
    ∀ i x y, |f (u i x) - f (u i y)| ≤ dst P x y}

lemma step_subset (P : Set (Expr ι → ℝ)) : step P ⊆ cube := fun _ h ↦ h.1

lemma step_mono {P Q : Set (Expr ι → ℝ)} (hQ : Q ⊆ cube) (h : P ⊆ Q) : step P ⊆ step Q :=
  fun _ hf ↦ ⟨hf.1, hf.2.1, hf.2.2.1, fun i x y ↦ (hf.2.2.2 i x y).trans (dst_mono hQ h x y)⟩

lemma isClosed_step (P : Set (Expr ι → ℝ)) : IsClosed (step P) := by
  have h : step P = cube ∩ ((⋂ (a) (b) (ha) (hb) (h) (x) (y),
      {f : Expr ι → ℝ | f (mix a b ha hb h x y) = a * f x + b * f y}) ∩
      ((⋂ (i) (j) (x), {f | f (u i (u j x)) = f (u j (u i x))}) ∩
        ⋂ (i) (x) (y), {f | |f (u i x) - f (u i y)| ≤ dst P x y})) := by
    ext f; simp only [step, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine isCompact_cube.isClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun ha ↦
      isClosed_iInter fun hb ↦ isClosed_iInter fun h ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun y ↦ isClosed_eq ?_ ?_ <;> fun_prop
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun x ↦
      isClosed_eq ?_ ?_ <;> fun_prop
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le ?_ ?_ <;> fun_prop

/-- The two invariants of the construction. -/
structure Good (P : Set (Expr ι → ℝ)) : Prop where
  same : ∀ i j x y, dst P (u i x) (u i y) = dst P (u j x) (u j y)
  cross : ∀ i l, i ≠ l → ∀ w w' δ, 0 < δ → dst P (u i w) (u l w') < 1 →
    ∃ z, ∀ m, dst P (u m w) (u l (u m z)) + dst P (u i (u m z)) (u m w')
      ≤ dst P (u i w) (u l w') + δ

lemma dst_cube {x y : Expr ι} (h : x ≠ y) : dst cube x y = 1 := by
  classical
  refine le_antisymm (dst_le_one Subset.rfl x y) ?_
  have hf : (fun z ↦ if z = x then (1 : ℝ) else 0) ∈ cube := by
    intro z; dsimp only; split <;> simp
  simpa [h.symm] using le_dst Subset.rfl hf x y

lemma good_cube : Good (cube : Set (Expr ι → ℝ)) where
  same i j x y := by
    by_cases h : x = y
    · subst h; simp
    · rw [dst_cube (by simpa using h), dst_cube (by simpa using h)]
  cross i l hil w w' δ _ h := by
    rw [dst_cube (by simp [hil])] at h
    exact absurd h (lt_irrefl _)

/-- The candidate for the distance from `u i p` to `u j y` if `i ≠ j`. -/
def bridge (P : Set (Expr ι → ℝ)) (i j : ι) (p y : Expr ι) : ℝ :=
  min 1 (⨅ z, dst P p (u j z) + dst P (u i z) y)

section Bridge

variable {P : Set (Expr ι → ℝ)} {i j l : ι} {p x y : Expr ι}

lemma bridge_nonneg : 0 ≤ bridge P i j p y :=
  le_min zero_le_one (Real.iInf_nonneg fun _ ↦ add_nonneg (dst_nonneg _ _) (dst_nonneg _ _))

lemma bridge_le_one : bridge P i j p y ≤ 1 := min_le_left _ _

lemma bridge_le (z : Expr ι) : bridge P i j p y ≤ dst P p (u j z) + dst P (u i z) y :=
  (min_le_right _ _).trans (ciInf_le ⟨0, by
    rintro _ ⟨w, rfl⟩; exact add_nonneg (dst_nonneg _ _) (dst_nonneg _ _)⟩ z)

lemma le_bridge {r : ℝ} (h1 : r ≤ 1) (h : ∀ z, r ≤ dst P p (u j z) + dst P (u i z) y) :
    r ≤ bridge P i j p y := le_min h1 (le_ciInf h)

lemma exists_of_bridge_lt {r : ℝ} (hr : r ≤ 1) (h : bridge P i j p y < r) :
    ∃ z, dst P p (u j z) + dst P (u i z) y < r := by
  rcases min_lt_iff.1 h with h1 | h1
  · exact absurd h1 (not_lt.2 hr)
  · exact exists_lt_of_ciInf_lt h1

lemma bridge_sub_le (hP : P ⊆ cube) : bridge P i j p x - bridge P i j p y ≤ dst P x y := by
  rw [sub_le_comm]
  refine le_bridge ((sub_le_self _ (dst_nonneg _ _)).trans bridge_le_one) fun z ↦ ?_
  have h1 := bridge_le (P := P) (i := i) (j := j) (p := p) (y := x) z
  have h2 := dst_triangle hP (u i z) y x
  rw [dst_comm y x] at h2
  linarith

lemma bridge_overlap (hP : P ⊆ cube) (h : Good P) :
    bridge P i l p (u i x) = dst P p (u l x) := by
  refine le_antisymm (by simpa using bridge_le (P := P) (i := i) (j := l) (p := p) (y := u i x) x) ?_
  refine le_bridge (dst_le_one hP _ _) fun z ↦ ?_
  rw [h.same i l z x]
  exact dst_triangle hP _ _ _

lemma bridge_swap_le (hP : P ⊆ cube) (h : Good P) (hil : i ≠ l) :
    bridge P i l p (u j x) ≤ bridge P i j p (u l x) := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  by_contra! hlt
  have h0 := bridge_le_one (P := P) (i := i) (j := l) (p := p) (y := u j x)
  have h1 : bridge P i j p (u l x) < 1 := by linarith
  obtain ⟨z, hz⟩ := exists_of_bridge_lt (r := min 1 (bridge P i j p (u l x) + δ / 2))
    (min_le_left _ _) (lt_min h1 (by linarith))
  have h2 : dst P (u i z) (u l x) < 1 := by
    linarith [dst_nonneg (P := P) p (u j z), min_le_left 1 (bridge P i j p (u l x) + δ / 2)]
  obtain ⟨w, hw⟩ := h.cross i l hil z x (δ / 2) (half_pos hδ) h2
  have h3 := hw j
  have h4 := bridge_le (P := P) (i := i) (j := l) (p := p) (y := u j x) (u j w)
  have h5 := dst_triangle hP p (u j z) (u l (u j w))
  linarith [min_le_right 1 (bridge P i j p (u l x) + δ / 2)]

end Bridge

/-! ### Test functions which attain the distance from an atom -/

/-- Affine extension of a function on atoms. -/
def ext (F : Expr ι → ℝ) : Expr ι → ℝ
  | base => F base
  | u i x => F (u i x)
  | mix a b _ _ _ x y => a * ext F x + b * ext F y

lemma ext_mem_cube {F : Expr ι → ℝ} (h : F ∈ cube) : ext F ∈ cube := by
  intro x
  induction x with
  | base => exact h _
  | u i x => exact h _
  | mix a b ha hb hab x y hx hy =>
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · calc a * ext F x + b * ext F y ≤ a * 1 + b * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by linarith

lemma ext_mem_step {P : Set (Expr ι → ℝ)} {F : Expr ι → ℝ} (h : F ∈ cube)
    (hc : ∀ i j x, F (u i (u j x)) = F (u j (u i x)))
    (hl : ∀ i x y, |F (u i x) - F (u i y)| ≤ dst P x y) : ext F ∈ step P :=
  ⟨ext_mem_cube h, fun _ _ _ _ _ _ _ ↦ rfl, hc, hl⟩

open Classical in
/-- The distance from the atom `u i p` to other atoms. -/
def atomDist (P : Set (Expr ι → ℝ)) (i : ι) (p : Expr ι) : Expr ι → ℝ
  | base => 1
  | u j x => if j = i then dst P p x else bridge P i j p x
  | mix _ _ _ _ _ _ _ => 0

lemma step_cross_le (P : Set (Expr ι → ℝ)) {i j : ι} (p y : Expr ι) :
    dst (step P) (u i p) (u j y) ≤ bridge P i j p y := by
  refine le_bridge (dst_le_one (step_subset P) _ _) fun z ↦ ?_
  have h1 := dst_triangle (step_subset P) (u i p) (u i (u j z)) (u j y)
  have h2 : dst (step P) (u i p) (u i (u j z)) ≤ dst P p (u j z) :=
    dst_le (dst_nonneg _ _) fun f hf ↦ hf.2.2.2 _ _ _
  have h3 : dst (step P) (u i (u j z)) (u j y) ≤ dst P (u i z) y :=
    dst_le (dst_nonneg _ _) fun f hf ↦ by rw [hf.2.2.1]; exact hf.2.2.2 _ _ _
  linarith

lemma dst_mix_le {P Q : Set (Expr ι → ℝ)} (hQ : Q ⊆ step P) (x : Expr ι) {a b : ℝ} (ha hb hab)
    (y z : Expr ι) : dst Q x (mix a b ha hb hab y z) ≤ a * dst Q x y + b * dst Q x z := by
  have hQ' := hQ.trans (step_subset P)
  refine dst_le (add_nonneg (mul_nonneg ha (dst_nonneg _ _)) (mul_nonneg hb (dst_nonneg _ _)))
    fun f hf ↦ ?_
  have h1 : f x - f (mix a b ha hb hab y z) = a * (f x - f y) + b * (f x - f z) := by
    rw [(hQ hf).2.1]; linear_combination (-f x) * hab
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_dst hQ' hf _ _) ha)
    (mul_le_mul_of_nonneg_left (le_dst hQ' hf _ _) hb)

section Atom

variable {P : Set (Expr ι → ℝ)} (hP : P ⊆ cube) (h : Good P)

include hP

lemma atomDist_mem_cube (i : ι) (p : Expr ι) : atomDist P i p ∈ cube := by
  intro x
  cases x with
  | base => simp [atomDist]
  | u j x =>
    simp only [atomDist]; split
    · exact ⟨dst_nonneg _ _, dst_le_one hP _ _⟩
    · exact ⟨bridge_nonneg, bridge_le_one⟩
  | mix a b ha hb hab x y => simp [atomDist]

include h

lemma ext_atomDist_mem (i : ι) (p : Expr ι) : ext (atomDist P i p) ∈ step P := by
  refine ext_mem_step (atomDist_mem_cube hP i p) (fun j l x ↦ ?_) fun j x y ↦ ?_
  · simp only [atomDist]
    by_cases hj : j = i <;> by_cases hl : l = i
    · subst hj; subst hl; rfl
    · subst hj; simp only [hl, ite_true, ite_false]
      exact (bridge_overlap hP h).symm
    · subst hl; simp only [hj, ite_true, ite_false]
      exact bridge_overlap hP h
    · simp only [hj, hl, ite_false]
      exact le_antisymm (bridge_swap_le hP h (Ne.symm hj)) (bridge_swap_le hP h (Ne.symm hl))
  · simp only [atomDist]
    split
    · rw [abs_le]
      have h1 := dst_triangle hP p x y
      have h2 := dst_triangle hP p y x
      rw [dst_comm y x] at h2
      constructor <;> linarith
    · rw [abs_le]
      have h1 := bridge_sub_le (i := i) (j := j) (p := p) (x := x) (y := y) hP
      have h2 := bridge_sub_le (i := i) (j := j) (p := p) (x := y) (y := x) hP
      rw [dst_comm y x] at h2
      constructor <;> linarith

/-- The distance from an atom `u i p`. -/
theorem step_atom (i : ι) (p y : Expr ι) :
    dst (step P) (u i p) y = ext (atomDist P i p) y := by
  refine le_antisymm ?_ ?_
  · induction y with
    | base => exact dst_le_one (step_subset P) _ _
    | u j y =>
      simp only [ext, atomDist]
      split
      · next hj => subst hj; exact dst_le (dst_nonneg _ _) fun f hf ↦ hf.2.2.2 _ _ _
      · exact step_cross_le P p y
    | mix a b ha hb hab y z hy hz =>
      exact (dst_mix_le Subset.rfl _ ha hb hab y z).trans
        (add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb))
  · have h1 := le_dst (step_subset P) (ext_atomDist_mem hP h i p) (u i p) y
    have h2 : ext (atomDist P i p) (u i p) = 0 := by simp [ext, atomDist]
    rw [h2, zero_sub, abs_neg] at h1
    exact (le_abs_self _).trans h1

lemma step_same (i : ι) (x y : Expr ι) : dst (step P) (u i x) (u i y) = dst P x y := by
  rw [step_atom hP h]; simp [ext, atomDist]

lemma step_cross {i j : ι} (hij : i ≠ j) (x y : Expr ι) :
    dst (step P) (u i x) (u j y) = bridge P i j x y := by
  rw [step_atom hP h]; simp [ext, atomDist, Ne.symm hij]

lemma good_step : Good (step P) where
  same i j x y := by rw [step_same hP h, step_same hP h]
  cross i l hil w w' δ hδ hlt := by
    rw [step_cross hP h hil] at hlt ⊢
    obtain ⟨z, hz⟩ := exists_of_bridge_lt (r := min 1 (bridge P i l w w' + δ))
      (min_le_left _ _) (lt_min hlt (by linarith))
    refine ⟨z, fun m ↦ ?_⟩
    have h1 : dst (step P) (u m w) (u l (u m z)) ≤ dst P w (u l z) :=
      dst_le (dst_nonneg _ _) fun f hf ↦ by rw [hf.2.2.1 l m]; exact hf.2.2.2 _ _ _
    have h2 : dst (step P) (u i (u m z)) (u m w') ≤ dst P (u i z) w' :=
      dst_le (dst_nonneg _ _) fun f hf ↦ by rw [hf.2.2.1 i m]; exact hf.2.2.2 _ _ _
    linarith [min_le_right 1 (bridge P i l w w' + δ)]

end Atom

/-! ### The limit -/

/-- The sets of test functions which define the successive distances. -/
def level : ℕ → Set (Expr ι → ℝ)
  | 0 => cube
  | n + 1 => step (level n)

lemma level_subset : ∀ n, (level n : Set (Expr ι → ℝ)) ⊆ cube
  | 0 => Subset.rfl
  | _ + 1 => step_subset _

lemma good_level : ∀ n, Good (level n : Set (Expr ι → ℝ))
  | 0 => good_cube
  | n + 1 => good_step (level_subset n) (good_level n)

lemma level_succ_subset : ∀ n, (level (n + 1) : Set (Expr ι → ℝ)) ⊆ level n
  | 0 => step_subset _
  | n + 1 => step_mono (level_subset n) (level_succ_subset n)

lemma isClosed_level : ∀ n, IsClosed (level n : Set (Expr ι → ℝ))
  | 0 => isCompact_cube.isClosed
  | _ + 1 => isClosed_step _

/-- The final set of test functions. -/
def tests : Set (Expr ι → ℝ) := ⋂ n, level n

lemma tests_subset_level (n : ℕ) : (tests : Set (Expr ι → ℝ)) ⊆ level n := iInter_subset _ n

lemma tests_subset : (tests : Set (Expr ι → ℝ)) ⊆ cube := tests_subset_level 0

lemma isCompact_tests : IsCompact (tests : Set (Expr ι → ℝ)) :=
  isCompact_cube.of_isClosed_subset (isClosed_iInter isClosed_level) tests_subset

/-- Uniform lower bounds for the distances pass to the limit, by compactness. -/
lemma le_dst_tests {x y : Expr ι} {r : ℝ} (h : ∀ n, r ≤ dst (level n) x y) :
    r ≤ dst tests x y := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rcases le_or_gt r δ with h0 | h0
  · linarith [dst_nonneg (P := tests) x y]
  let A : Set (Expr ι → ℝ) := {f | r - δ ≤ |f x - f y|}
  have hA : IsClosed A := isClosed_le continuous_const (by fun_prop)
  have hne : ∀ n, (level n ∩ A).Nonempty := by
    intro n
    by_contra! he
    have := dst_le (P := level n) (x := x) (y := y) (r := r - δ) (by linarith) fun f hf ↦ by
      by_contra! hf'
      exact he.subset (show f ∈ level n ∩ A from ⟨hf, hf'.le⟩)
    linarith [h n]
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ level n ∩ A) (fun n _ hf ↦ ⟨level_succ_subset n hf.1, hf.2⟩) hne
    (isCompact_cube.inter_right hA) fun n ↦ (isClosed_level n).inter hA
  rw [mem_iInter] at hf
  have h1 : r - δ ≤ |f x - f y| := (hf 0).2
  linarith [le_dst tests_subset (mem_iInter.2 fun n ↦ (hf n).1) x y]

/-- The final set of test functions is a fixed point of the construction. -/
theorem step_tests : step tests = (tests : Set (Expr ι → ℝ)) := by
  refine Subset.antisymm (fun f hf ↦ mem_iInter.2 fun n ↦ ?_) fun f hf ↦ ?_
  · cases n with
    | zero => exact hf.1
    | succ n => exact step_mono (level_subset n) (tests_subset_level n) hf
  · have h1 := tests_subset_level 1 hf
    exact ⟨h1.1, h1.2.1, h1.2.2.1, fun i x y ↦
      le_dst_tests fun n ↦ (tests_subset_level (n + 1) hf).2.2.2 i x y⟩

lemma good_tests : Good (tests : Set (Expr ι → ℝ)) := by
  have h : ∀ i x y, dst tests (u i x) (u i y) = dst (tests : Set (Expr ι → ℝ)) x y := by
    intro i x y
    refine le_antisymm (dst_le (dst_nonneg _ _) fun f hf ↦ ?_) (le_dst_tests fun n ↦ ?_)
    · rw [← step_tests] at hf; exact hf.2.2.2 i x y
    · refine (dst_mono (level_subset n) (tests_subset_level n) x y).trans ?_
      rw [← step_same (level_subset n) (good_level n) i]
      exact dst_mono (level_subset n) (level_succ_subset n) _ _
  refine ⟨fun i j x y ↦ by rw [h, h], fun i l hil w w' δ hδ hlt ↦ ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, dst (level n) (u i w) (u l w') <
      min 1 (dst tests (u i w) (u l w') + δ / 2) := by
    by_contra! hn
    exact absurd (le_dst_tests hn) (not_le.2 (lt_min hlt (by linarith)))
  obtain ⟨z, hz⟩ := (good_level n).cross i l hil w w' (δ / 2) (half_pos hδ)
    (hn.trans_le (min_le_left _ _))
  refine ⟨z, fun m ↦ ?_⟩
  have h1 := dst_mono (level_subset n) (tests_subset_level n) (u m w) (u l (u m z))
  have h2 := dst_mono (level_subset n) (tests_subset_level n) (u i (u m z)) (u m w')
  linarith [hz m, min_le_right 1 (dst tests (u i w) (u l w') + δ / 2)]

/-! ### The final distance -/

/-- The final distance. -/
def d (x y : Expr ι) : ℝ := dst tests x y

lemma d_nonneg (x y : Expr ι) : 0 ≤ d x y := dst_nonneg _ _

lemma d_le_one (x y : Expr ι) : d x y ≤ 1 := dst_le_one tests_subset _ _

@[simp] lemma d_self (x : Expr ι) : d x x = 0 := dst_self _

lemma d_comm (x y : Expr ι) : d x y = d y x := dst_comm _ _

lemma d_triangle (x y z : Expr ι) : d x z ≤ d x y + d y z := dst_triangle tests_subset _ _ _

/-- The operations preserve the distance. -/
theorem d_u (i : ι) (x y : Expr ι) : d (u i x) (u i y) = d x y := by
  have := step_same tests_subset good_tests i x y
  rwa [step_tests] at this

/-- The operations commute. -/
theorem d_u_u (i j : ι) (x : Expr ι) : d (u i (u j x)) (u j (u i x)) = 0 := by
  refine le_antisymm (dst_le le_rfl fun f hf ↦ ?_) (d_nonneg _ _)
  rw [← step_tests] at hf
  rw [hf.2.2.1 i j x]; simp

/-- Small distances between values of two different operations come from a common expression. -/
theorem exists_of_d_lt {i j : ι} (hij : i ≠ j) {x y : Expr ι} {r : ℝ} (hr : r ≤ 1)
    (h : d (u i x) (u j y) < r) : ∃ z, d x (u j z) + d (u i z) y < r := by
  have h1 := step_cross tests_subset good_tests hij x y
  rw [step_tests] at h1
  exact exists_of_bridge_lt hr (h1 ▸ h)

lemma d_u_base (i : ι) (x : Expr ι) : d (u i x) base = 1 := by
  have := step_atom tests_subset good_tests i x base
  rw [step_tests] at this
  exact this

/-- The distance from an atom `u i x` is affine. -/
theorem d_u_mix (i : ι) (x : Expr ι) {a b : ℝ} (ha hb hab) (y z : Expr ι) :
    d (u i x) (mix a b ha hb hab y z) = a * d (u i x) y + b * d (u i x) z := by
  have h := step_atom tests_subset good_tests i x
  rw [step_tests] at h
  simp only [d, h, ext]

/-- Affine functions with the Lipschitz property on atoms are test functions. -/
theorem ext_sub_le {F : Expr ι → ℝ} (h : F ∈ cube)
    (hc : ∀ i j x, F (u i (u j x)) = F (u j (u i x)))
    (hl : ∀ i x y, |F (u i x) - F (u i y)| ≤ d x y) (x y : Expr ι) :
    |ext F x - ext F y| ≤ d x y := by
  have h1 := ext_mem_step h hc hl
  rw [step_tests] at h1
  exact le_dst tests_subset h1 x y

/-- The distance from `base` is affine. -/
theorem d_base_mix {a b : ℝ} (ha hb hab) (y z : Expr ι) :
    d base (mix a b ha hb hab y z) = a * d base y + b * d base z := by
  let F : Expr ι → ℝ := fun x ↦ match x with
    | base => 0
    | _ => 1
  have hF : F ∈ cube := by intro x; cases x <;> simp [F]
  have h : ∀ x, d base x = ext F x := by
    intro x
    refine le_antisymm ?_ ?_
    · induction x with
      | base => simp [ext, F]
      | u i x => exact d_le_one _ _
      | mix a b ha hb hab x y hx hy =>
        exact (dst_mix_le (P := tests) step_tests.ge _ ha hb hab x y).trans
          (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
    · have h1 := ext_sub_le hF (fun _ _ _ ↦ rfl) (fun i x y ↦ by simpa [F] using d_nonneg x y)
        base x
      have h2 : ext F base = 0 := rfl
      rw [h2, zero_sub, abs_neg] at h1
      exact (le_abs_self _).trans h1
  rw [h, h, h]; rfl

end Expr

end BaillonL1
