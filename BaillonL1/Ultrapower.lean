/-
Fixed point sets in ultrapowers: a negative answer to a question of Wiśnicki.
-/
module

public import BaillonL1.ApproxFixedPoints
public import BaillonL1.Statements
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Algebra.SeparationQuotient.Basic

@[expose] public section

open Set Filter Topology

noncomputable section

namespace BaillonL1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Ultrapowers of normed spaces -/

variable (𝒰 : Ultrafilter ℕ)

/-- Bounded sequences. -/
def bdd (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (ℕ → E) where
  carrier := {x | ∃ M, ∀ n, ‖x n‖ ≤ M}
  add_mem' := by
    rintro x y ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M + N, fun n ↦ (norm_add_le _ _).trans (add_le_add (hM n) (hN n))⟩
  zero_mem' := ⟨0, fun n ↦ by simp⟩
  smul_mem' := by
    rintro c x ⟨M, hM⟩
    exact ⟨‖c‖ * M, fun n ↦ by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)⟩

/-- Bounded sequences, to be equipped with the seminorm `lim_𝒰 ‖xₙ‖`. -/
def Pre (_ : Ultrafilter ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type := bdd E

instance : AddCommGroup (Pre 𝒰 E) := inferInstanceAs (AddCommGroup (bdd E))

instance : Module ℝ (Pre 𝒰 E) := inferInstanceAs (Module ℝ (bdd E))

variable {𝒰}

/-- The terms of a bounded sequence. -/
def Pre.seq (x : Pre 𝒰 E) : ℕ → E := x.1

lemma seq_add (x y : Pre 𝒰 E) (n : ℕ) : (x + y).seq n = x.seq n + y.seq n := rfl

lemma seq_neg (x : Pre 𝒰 E) (n : ℕ) : (-x).seq n = -x.seq n := rfl

lemma seq_sub (x y : Pre 𝒰 E) (n : ℕ) : (x - y).seq n = x.seq n - y.seq n := rfl

lemma seq_smul (c : ℝ) (x : Pre 𝒰 E) (n : ℕ) : (c • x).seq n = c • x.seq n := rfl

lemma exists_lim (x : Pre 𝒰 E) : ∃ l, Tendsto (fun n ↦ ‖x.seq n‖) 𝒰 (𝓝 l) := by
  obtain ⟨M, hM⟩ := x.2
  have hc : IsCompact (Icc (0 : ℝ) M) := isCompact_Icc
  obtain ⟨l, -, hl⟩ := hc.ultrafilter_le_nhds (𝒰.map fun n ↦ ‖x.seq n‖)
    (le_principal_iff.2 (mem_map.2 (univ_mem' fun n ↦ ⟨norm_nonneg _, hM n⟩)))
  exact ⟨l, hl⟩

/-- The limit of the norms along the ultrafilter. -/
def ulim (x : Pre 𝒰 E) : ℝ := (exists_lim x).choose

lemma ulim_spec (x : Pre 𝒰 E) : Tendsto (fun n ↦ ‖x.seq n‖) 𝒰 (𝓝 (ulim x)) :=
  (exists_lim x).choose_spec

lemma ulim_eq {x : Pre 𝒰 E} {l : ℝ} (h : Tendsto (fun n ↦ ‖x.seq n‖) 𝒰 (𝓝 l)) : ulim x = l :=
  tendsto_nhds_unique (ulim_spec x) h

instance : SeminormedAddCommGroup (Pre 𝒰 E) := AddGroupSeminorm.toSeminormedAddCommGroup
  { toFun := ulim
    map_zero' := ulim_eq (by
      have : (fun n ↦ ‖(0 : Pre 𝒰 E).seq n‖) = fun _ ↦ (0 : ℝ) := funext fun n ↦ norm_zero
      rw [this]; exact tendsto_const_nhds)
    add_le' := fun x y ↦ le_of_tendsto_of_tendsto' (ulim_spec (x + y))
      ((ulim_spec x).add (ulim_spec y)) fun n ↦ by rw [seq_add]; exact norm_add_le _ _
    neg' := fun x ↦ ulim_eq (by simpa only [seq_neg, norm_neg] using ulim_spec x) }

lemma norm_pre (x : Pre 𝒰 E) : Tendsto (fun n ↦ ‖x.seq n‖) 𝒰 (𝓝 ‖x‖) := ulim_spec x

instance : NormedSpace ℝ (Pre 𝒰 E) where
  norm_smul_le c x := le_of_eq (ulim_eq (by
    simpa only [seq_smul, norm_smul] using (norm_pre x).const_mul ‖c‖))

variable (𝒰) in
/-- The ultrapower of a normed space. -/
abbrev Ultra (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type :=
  SeparationQuotient (Pre 𝒰 E)

/-- The class of a bounded sequence. -/
def cls (x : Pre 𝒰 E) : Ultra 𝒰 E := SeparationQuotient.mk x

lemma norm_cls_sub (x y : Pre 𝒰 E) : ‖cls x - cls y‖ = ‖x - y‖ := by
  rw [cls, cls, ← SeparationQuotient.mk_sub, SeparationQuotient.norm_mk]

lemma norm_cls_sub_le {x y : Pre 𝒰 E} {r : ℝ} (h : ∀ n, ‖x.seq n - y.seq n‖ ≤ r) :
    ‖cls x - cls y‖ ≤ r := by
  rw [norm_cls_sub]
  exact le_of_tendsto' (norm_pre (x - y)) h

lemma le_norm_cls_sub {x y : Pre 𝒰 E} {r : ℝ} (h : ∀ n, r ≤ ‖x.seq n - y.seq n‖) :
    r ≤ ‖cls x - cls y‖ := by
  rw [norm_cls_sub]
  exact ge_of_tendsto' (norm_pre (x - y)) h

lemma norm_cls_sub_mono {x y x' y' : Pre 𝒰 E}
    (h : ∀ n, ‖x.seq n - y.seq n‖ ≤ ‖x'.seq n - y'.seq n‖) :
    ‖cls x - cls y‖ ≤ ‖cls x' - cls y'‖ := by
  rw [norm_cls_sub, norm_cls_sub]
  exact le_of_tendsto_of_tendsto' (norm_pre (x - y)) (norm_pre (x' - y')) h

variable (𝒰) in
/-- The set of all classes of sequences in `K`. -/
def pow (K : Set E) : Set (Ultra 𝒰 E) := {z | ∃ x : Pre 𝒰 E, (∀ n, x.seq n ∈ K) ∧ cls x = z}

open Classical in
variable (𝒰) in
/-- The map `[xₙ] ↦ [F xₙ]` on the set of all classes of sequences in `K` (with an irrelevant value
at all other points). -/
def ext (K : Set E) (F : E → E) (z : Ultra 𝒰 E) : Ultra 𝒰 E :=
  if h : ∃ w, ∃ x y : Pre 𝒰 E, (∀ n, x.seq n ∈ K) ∧ (∀ n, y.seq n = F (x.seq n)) ∧
    cls x = z ∧ cls y = w then h.choose else z

/-- The hypotheses on a map: it is a nonexpansive self-map of `K`. -/
structure Nonexp (K : Set E) (F : E → E) : Prop where
  maps : MapsTo F K K
  le : ∀ x ∈ K, ∀ y ∈ K, ‖F x - F y‖ ≤ ‖x - y‖

lemma ext_cls {K : Set E} {F : E → E} (hF : Nonexp K F) {x y : Pre 𝒰 E}
    (hx : ∀ n, x.seq n ∈ K) (hy : ∀ n, y.seq n = F (x.seq n)) : ext 𝒰 K F (cls x) = cls y := by
  have h : ∃ w, ∃ x' y' : Pre 𝒰 E, (∀ n, x'.seq n ∈ K) ∧ (∀ n, y'.seq n = F (x'.seq n)) ∧
    cls x' = cls x ∧ cls y' = w := ⟨_, x, y, hx, hy, rfl, rfl⟩
  rw [ext, dite_eq_left h]
  obtain ⟨x', y', h1, h2, h3, h4⟩ := h.choose_spec
  rw [← h4, ← sub_eq_zero, ← norm_le_zero_iff]
  calc ‖cls y' - cls y‖ ≤ ‖cls x' - cls x‖ := norm_cls_sub_mono fun n ↦ by
        rw [h2, hy]; exact hF.le _ (h1 n) _ (hx n)
    _ = 0 := by rw [h3, sub_self, norm_zero]

/-- A bounded convex set. -/
structure Body (K : Set E) : Prop where
  nonempty : K.Nonempty
  convex : Convex ℝ K
  diam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 1

lemma Body.bdd {K : Set E} (hK : Body K) {x : ℕ → E} (hx : ∀ n, x n ∈ K) :
    ∃ M, ∀ n, ‖x n‖ ≤ M := by
  obtain ⟨a, ha⟩ := hK.nonempty
  refine ⟨1 + ‖a‖, fun n ↦ ?_⟩
  have := norm_add_le (x n - a) a
  rw [sub_add_cancel] at this
  linarith [hK.diam _ (hx n) _ ha]

variable (𝒰) in
/-- The point of the ultrapower given by a sequence in a bounded convex set. -/
def Body.pt {K : Set E} (hK : Body K) {x : ℕ → E} (hx : ∀ n, x n ∈ K) : Pre 𝒰 E :=
  ⟨x, hK.bdd hx⟩

lemma ext_pt {K : Set E} (hK : Body K) {F : E → E} (hF : Nonexp K F) {x : ℕ → E}
    (hx : ∀ n, x n ∈ K) :
    ext 𝒰 K F (cls (hK.pt 𝒰 hx)) = cls (hK.pt 𝒰 fun n ↦ hF.maps (hx n)) :=
  ext_cls hF hx fun _ ↦ rfl

lemma pow_eq {K : Set E} (hK : Body K) {z : Ultra 𝒰 E} (hz : z ∈ pow 𝒰 K) :
    ∃ (x : ℕ → E) (hx : ∀ n, x n ∈ K), z = cls (hK.pt 𝒰 hx) := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x.seq, hx, rfl⟩

lemma pt_mem_pow {K : Set E} (hK : Body K) {x : ℕ → E} (hx : ∀ n, x n ∈ K) :
    cls (hK.pt 𝒰 hx) ∈ pow 𝒰 K := ⟨hK.pt 𝒰 hx, hx, rfl⟩

lemma body_pow {K : Set E} (hK : Body K) : Body (pow 𝒰 K) where
  nonempty := by
    obtain ⟨a, ha⟩ := hK.nonempty
    exact ⟨_, pt_mem_pow hK fun _ ↦ ha⟩
  convex := by
    intro z hz w hw a b ha hb hab
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨a • x + b • y, fun n ↦ hK.convex (hx n) (hy n) ha hb hab, rfl⟩
  diam := by
    intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hw
    exact norm_cls_sub_le fun n ↦ hK.diam _ (hx n) _ (hy n)

lemma nonexp_ext {K : Set E} (hK : Body K) {F : E → E} (hF : Nonexp K F) :
    Nonexp (pow 𝒰 K) (ext 𝒰 K F) where
  maps := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := pow_eq hK hz
    rw [ext_pt hK hF hx]; exact pt_mem_pow hK _
  le := by
    intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := pow_eq hK hz
    obtain ⟨y, hy, rfl⟩ := pow_eq hK hw
    rw [ext_pt hK hF hx, ext_pt hK hF hy]
    exact norm_cls_sub_mono fun n ↦ hF.le _ (hx n) _ (hy n)

/-- The induced map has a fixed point if the ultrafilter is free. -/
theorem exists_fixed {K : Set E} (hK : Body K) {F : E → E} (hF : Nonexp K F)
    (hU : (𝒰 : Filter ℕ) ≤ cofinite) : ∃ z ∈ pow 𝒰 K, ext 𝒰 K F z = z := by
  choose x hx h using fun n : ℕ ↦
    exists_approx hK.nonempty hK.convex hK.diam hF.maps hF.le (Nat.one_div_pos_of_nat (n := n))
  refine ⟨_, pt_mem_pow hK hx, ?_⟩
  rw [ext_pt hK hF hx, ← sub_eq_zero, ← norm_eq_zero, norm_cls_sub]
  refine tendsto_nhds_unique (norm_pre _) ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (h n).le) ?_
  exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Nat.cofinite_eq_atTop ▸ hU)

/-- `R` is a nonexpansive retraction of `K` onto `A`. -/
structure Retraction {F : Type} [NormedAddCommGroup F] (K A : Set F) (R : F → F) : Prop where
  maps : MapsTo R K A
  fix : ∀ z ∈ A, R z = z
  le : ∀ z ∈ K, ∀ w ∈ K, ‖R z - R w‖ ≤ ‖z - w‖

/-- The set of all fixed points of the map induced by `F`. -/
def fixSet (𝒰 : Ultrafilter ℕ) (K : Set E) (F : E → E) : Set (Ultra 𝒰 E) :=
  {z ∈ pow 𝒰 K | ext 𝒰 K F z = z}

/-- A retraction with Lipschitz bound `L` on its domain. -/
structure LipRetraction {F : Type} [NormedAddCommGroup F] (K A : Set F) (R : F → F) (L : ℝ) :
    Prop where
  maps : MapsTo R K A
  fix : ∀ z ∈ A, R z = z
  le : ∀ z ∈ K, ∀ w ∈ K, ‖R z - R w‖ ≤ L * ‖z - w‖

/-- The gap gives a quantitative obstruction when the domain has radius at most one half. -/
theorem retraction_lower_bound {K : Set E} (hK : Body K) {F G : E → E}
    (hF : Nonexp K F) (hG : Nonexp K G)
    (hc : ∀ x ∈ K, F (G x) = G (F x)) (hgap : ∀ x ∈ K, 1 ≤ ‖F x - G x‖)
    {c : E} (hcK : c ∈ K) (hrad : ∀ x ∈ K, ‖c - x‖ ≤ 1 / 2)
    {R : Ultra 𝒰 E → Ultra 𝒰 E} {L : ℝ}
    (hR : LipRetraction (pow 𝒰 K) (fixSet 𝒰 K F) R L) : 3 ≤ L := by
  by_contra! hL
  let B := pow 𝒰 K
  let a := cls (hK.pt 𝒰 (x := fun _ ↦ c) fun _ ↦ hcK)
  have ha : a ∈ B := pt_mem_pow hK _
  have ha' : ∀ w ∈ B, ‖a - w‖ ≤ 1 / 2 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := pow_eq hK hw
    exact norm_cls_sub_le fun n ↦ hrad _ (hx n)
  have hG' := nonexp_ext (𝒰 := 𝒰) hK hG
  let D := fun z ↦ ext 𝒰 K G (R z)
  have hD : MapsTo D B B := fun _ hz ↦ hG'.maps (hR.maps hz).1
  let H := fun z ↦ (1 / 3 : ℝ) • D z + (2 / 3 : ℝ) • a
  have hB : Body B := body_pow hK
  have hH : MapsTo H B B := fun _ hz ↦
    hB.convex (hD hz) ha (by norm_num) (by norm_num) (by norm_num)
  have hle : ∀ z ∈ B, ∀ w ∈ B, ‖H z - H w‖ ≤ ‖z - w‖ := by
    intro z hz w hw
    have h := (hG'.le _ (hR.maps hz).1 _ (hR.maps hw).1).trans (hR.le _ hz _ hw)
    change ‖D z - D w‖ ≤ L * ‖z - w‖ at h
    rw [show H z - H w = (1 / 3 : ℝ) • (D z - D w) by simp [H, smul_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    linarith [mul_le_mul_of_nonneg_right hL.le (norm_nonneg (z - w))]
  obtain ⟨z, hz, h⟩ := exists_approx hB.nonempty hB.convex hB.diam hH hle
    (by linarith : 0 < (3 - L) / 9)
  have hnear : ‖D z - H z‖ ≤ 1 / 3 := by
    rw [norm_sub_rev, show H z - D z = (2 / 3 : ℝ) • (a - D z) by
      unfold H
      rw [smul_sub, add_comm, add_sub_assoc, ← neg_sub (D z),
        show D z - (1 / 3 : ℝ) • D z = (2 / 3 : ℝ) • D z by
          rw [← one_smul ℝ (D z)]
          simp only [smul_smul, mul_one, ← sub_smul]
          norm_num, sub_eq_add_neg],
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith [ha' _ (hD hz)]
  obtain ⟨h1, h2⟩ := hR.maps hz
  have h3 : ext 𝒰 K G (R z) ∈ fixSet 𝒰 K F := by
    refine ⟨hG'.maps h1, ?_⟩
    nth_rewrite 2 [← h2]
    obtain ⟨x, hx, e⟩ := pow_eq hK h1
    rw [e, ext_pt hK hG hx, ext_pt hK hF, ext_pt hK hF hx, ext_pt hK hG]
    congr 2
    exact funext fun n ↦ hc _ (hx n)
  have h4 : 1 ≤ ‖ext 𝒰 K F (R z) - ext 𝒰 K G (R z)‖ := by
    obtain ⟨x, hx, e⟩ := pow_eq hK h1
    rw [e, ext_pt hK hG hx, ext_pt hK hF hx]
    exact le_norm_cls_sub fun n ↦ hgap _ (hx n)
  have h5 := hR.le _ hz _ h3.1
  rw [hR.fix _ h3] at h5
  rw [h2] at h4
  have h6 : 1 ≤ L * ‖z - D z‖ := h4.trans h5
  have h7 : ‖z - D z‖ < (3 - L) / 9 + 1 / 3 := by
    rw [norm_sub_rev]
    linarith [norm_sub_le_norm_sub_add_norm_sub (D z) (H z) z]
  by_cases hn : L < 0
  · linarith [mul_nonpos_of_nonpos_of_nonneg hn.le (norm_nonneg (z - D z))]
  nlinarith [mul_le_mul_of_nonneg_left h7.le (le_of_not_gt hn), sq_pos_of_pos (sub_pos.mpr hL)]

/-- If two commuting nonexpansive maps are at distance at least one at each point, then the fixed
point set of the map induced by the first one is not a nonexpansive retract. -/
theorem not_retract {K : Set E} (hK : Body K) {F G : E → E} (hF : Nonexp K F) (hG : Nonexp K G)
    (hc : ∀ x ∈ K, F (G x) = G (F x)) (hgap : ∀ x ∈ K, 1 ≤ ‖F x - G x‖) :
    ¬ ∃ R, Retraction (pow 𝒰 K) (fixSet 𝒰 K F) R := by
  rintro ⟨R, hR⟩
  have hG' := nonexp_ext (𝒰 := 𝒰) hK hG
  obtain ⟨z, hz, h⟩ := exists_approx (G := fun z ↦ ext 𝒰 K G (R z)) (body_pow (𝒰 := 𝒰) hK).nonempty
    (body_pow hK).convex (body_pow hK).diam (fun z hz ↦ hG'.maps (hR.maps hz).1)
    (fun z hz w hw ↦ (hG'.le _ (hR.maps hz).1 _ (hR.maps hw).1).trans (hR.le _ hz _ hw))
    zero_lt_one
  obtain ⟨h1, h2⟩ := hR.maps hz
  have h3 : ext 𝒰 K G (R z) ∈ fixSet 𝒰 K F := by
    refine ⟨hG'.maps h1, ?_⟩
    nth_rewrite 2 [← h2]
    obtain ⟨x, hx, e⟩ := pow_eq hK h1
    rw [e, ext_pt hK hG hx, ext_pt hK hF, ext_pt hK hF hx, ext_pt hK hG]
    congr 2
    exact funext fun n ↦ hc _ (hx n)
  have h4 : 1 ≤ ‖ext 𝒰 K F (R z) - ext 𝒰 K G (R z)‖ := by
    obtain ⟨x, hx, e⟩ := pow_eq hK h1
    rw [e, ext_pt hK hG hx, ext_pt hK hF hx]
    exact le_norm_cls_sub fun n ↦ hgap _ (hx n)
  have h5 := hR.le _ h3.1 _ hz
  rw [hR.fix _ h3, norm_sub_rev] at h5
  rw [h2] at h4
  exact absurd (h4.trans h5) (not_le.2 h)

/-! ### The order interval -/

lemma body_interval : Body interval where
  nonempty := ⟨0, zero_mem⟩
  convex := convex_interval
  diam _ hf _ hg := by rw [← dist_eq_norm]; exact dist_interval hf hg

lemma Parametrization.nonexp_S (q : Parametrization) : Nonexp interval q.S :=
  ⟨fun f _ ↦ q.S_mem f, fun _ hf _ hg ↦ (q.S_norm hf hg).le⟩

lemma Parametrization.nonexp_T (q : Parametrization) : Nonexp interval q.T :=
  ⟨fun f _ ↦ one_sub_mem (q.S_mem f), fun _ hf _ hg ↦ (q.T_norm hf hg).le⟩

lemma half_radius (x : L1I) (hx : x ∈ interval) : ‖half - x‖ ≤ 1 / 2 := by
  have h := body_interval.diam _ (one_sub_mem hx) _ hx
  have he : one - x - x = (2 : ℝ) • (half - x) := by
    rw [smul_sub, half, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, two_smul]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

/-- **A negative answer to a question of Wiśnicki.**  In the ultrapower of the order interval of
`L¹[0,1]`, the fixed point sets of the maps induced by `S` and by `T` are nonempty, and they are not
nonexpansive retracts. -/
theorem Parametrization.wisnicki (q : Parametrization) (𝒰 : Ultrafilter ℕ)
    (hU : (𝒰 : Filter ℕ) ≤ cofinite) :
    ((fixSet 𝒰 interval q.S).Nonempty ∧
      ¬ ∃ R, Retraction (pow 𝒰 interval) (fixSet 𝒰 interval q.S) R) ∧
    ((fixSet 𝒰 interval q.T).Nonempty ∧
      ¬ ∃ R, Retraction (pow 𝒰 interval) (fixSet 𝒰 interval q.T) R) := by
  refine ⟨⟨?_, not_retract body_interval q.nonexp_S q.nonexp_T (fun f _ ↦ q.S_one_sub f)
    fun f _ ↦ (q.gap f).ge⟩, ?_, not_retract body_interval q.nonexp_T q.nonexp_S
    (fun f _ ↦ (q.S_one_sub f).symm) fun f _ ↦ by rw [norm_sub_rev]; exact (q.gap f).ge⟩
  · obtain ⟨z, h1, h2⟩ := exists_fixed body_interval q.nonexp_S hU
    exact ⟨z, h1, h2⟩
  · obtain ⟨z, h1, h2⟩ := exists_fixed body_interval q.nonexp_T hU
    exact ⟨z, h1, h2⟩

end BaillonL1
