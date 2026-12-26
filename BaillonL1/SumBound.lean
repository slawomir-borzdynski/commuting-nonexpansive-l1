/-
The main estimate for finitely many commuting maps: the distances from the points `T i x` to any
point `y` add up to at least `k - 1`.
-/
module

public import BaillonL1.Expressions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

open Set Finset

noncomputable section

namespace BaillonL1

namespace Expr

variable {ι : Type}

/-! ### Words -/

/-- Application of several operations. -/
def word : List ι → Expr ι → Expr ι
  | [], x => x
  | i :: w, x => u i (word w x)

lemma d_eq_zero_trans {x y z : Expr ι} (h1 : d x y = 0) (h2 : d y z = 0) : d x z = 0 :=
  le_antisymm (by linarith [d_triangle x y z]) (d_nonneg _ _)

lemma d_congr_left {x x' : Expr ι} (h : d x x' = 0) (y : Expr ι) : d x y = d x' y := by
  have h1 := d_triangle x x' y
  have h2 := d_triangle x' x y
  rw [d_comm x' x] at h2
  linarith

lemma d_congr_right {y y' : Expr ι} (h : d y y' = 0) (x : Expr ι) : d x y = d x y' := by
  rw [d_comm x y, d_comm x y', d_congr_left h]

lemma d_word (w : List ι) (x y : Expr ι) : d (word w x) (word w y) = d x y := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (d_u i _ _).trans ih

lemma d_word_u (w : List ι) (i : ι) (x : Expr ι) : d (word w (u i x)) (u i (word w x)) = 0 := by
  induction w with
  | nil => exact d_self _
  | cons j w ih => exact d_eq_zero_trans ((d_u j _ _).trans ih) (d_u_u j i _)

lemma d_word_word (v w : List ι) (x : Expr ι) : d (word v (word w x)) (word w (word v x)) = 0 := by
  induction v with
  | nil => exact d_self _
  | cons i v ih =>
    refine d_eq_zero_trans ((d_u i _ _).trans ih) ?_
    rw [d_comm]; exact d_word_u w i _

/-- An operation which occurs in a word can be moved to the front. -/
lemma d_word_erase [DecidableEq ι] {i : ι} {w : List ι} (h : i ∈ w) (x : Expr ι) :
    d (word w x) (u i (word (w.erase i) x)) = 0 := by
  induction w with
  | nil => simp at h
  | cons j w ih =>
    by_cases hj : j = i
    · subst hj; rw [List.erase_cons_head]; exact d_self _
    · rw [List.erase_cons_tail (by simpa using hj)]
      have h' : i ∈ w := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hj
        · exact h
      exact d_eq_zero_trans ((d_u j _ _).trans (ih h')) (d_u_u j i _)

lemma d_word_base {w : List ι} (hw : w ≠ []) (x : Expr ι) : d (word w x) base = 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w => exact d_u_base i _

/-- The distance from the value of a nonempty word is affine. -/
lemma d_word_mix {w : List ι} (hw : w ≠ []) (x : Expr ι) {a b : ℝ} (ha hb hab) (y z : Expr ι) :
    d (word w x) (mix a b ha hb hab y z) = a * d (word w x) y + b * d (word w x) z := by
  cases w with
  | nil => exact absurd rfl hw
  | cons i w => exact d_u_mix i _ ha hb hab y z

/-- Small distances between the values of an operation and of a word without this operation. -/
lemma exists_of_d_u_word_lt {i : ι} {w : List ι} (hw : w ≠ []) (hi : i ∉ w) :
    ∀ {x y : Expr ι} {r : ℝ}, r ≤ 1 → d (u i x) (word w y) < r →
      ∃ z, d x (word w z) + d (u i z) y < r := by
  induction w with
  | nil => exact absurd rfl hw
  | cons j w ih =>
    intro x y r hr h
    have hij : i ≠ j := fun h ↦ hi (h ▸ List.mem_cons_self)
    obtain ⟨z, hz⟩ := exists_of_d_lt hij hr h
    rcases eq_or_ne w [] with rfl | hw'
    · exact ⟨z, hz⟩
    · obtain ⟨z', hz'⟩ := ih hw' (fun h ↦ hi (List.mem_cons_of_mem _ h)) (x := z) (y := y)
        (r := r - d x (u j z)) (by linarith [d_nonneg x (u j z)]) (by linarith)
      refine ⟨z', ?_⟩
      have h1 := d_triangle x (u j z) (u j (word w z'))
      rw [d_u] at h1
      change d x (u j (word w z')) + _ < r
      linarith

/-- Small distances between the values of two words without common operations. -/
lemma exists_of_d_word_lt {v w : List ι} (hv : v ≠ []) (hw : w ≠ []) (h : ∀ i ∈ v, i ∉ w) :
    ∀ {x y : Expr ι} {r : ℝ}, r ≤ 1 → d (word v x) (word w y) < r →
      ∃ z, d x (word w z) + d (word v z) y < r := by
  induction v with
  | nil => exact absurd rfl hv
  | cons i v ih =>
    intro x y r hr hlt
    obtain ⟨z, hz⟩ := exists_of_d_u_word_lt hw (h i List.mem_cons_self) hr hlt
    rcases eq_or_ne v [] with rfl | hv'
    · exact ⟨z, hz⟩
    · obtain ⟨z', hz'⟩ := ih hv' (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) (x := x) (y := z)
        (r := r - d (u i z) y) (by linarith [d_nonneg (u i z) y]) (by linarith)
      refine ⟨z', ?_⟩
      have h1 := d_triangle (u i (word v z')) (u i z) y
      rw [d_u] at h1
      change _ + d (u i (word v z')) y < r
      linarith

lemma d_word_base_word {v w : List ι} (hv : v ≠ []) (hw : w ≠ []) (h : ∀ i ∈ v, i ∉ w)
    (y : Expr ι) : d (word v base) (word w y) = 1 := by
  refine le_antisymm (d_le_one _ _) ?_
  by_contra! hlt
  obtain ⟨z, hz⟩ := exists_of_d_word_lt hv hw h le_rfl hlt
  rw [d_comm base, d_word_base hw] at hz
  linarith [d_nonneg (word v z) y]

lemma d_word_word_le {v w : List ι} (x y z : Expr ι) :
    d (word v x) (word w y) ≤ d x (word w z) + d (word v z) y := by
  have h1 := d_triangle (word v x) (word v (word w z)) (word w y)
  rw [d_word, d_congr_left (d_word_word v w z), d_word] at h1
  exact h1

/-- The distance between the values of two words without common operations is concave in the second
variable. -/
lemma le_d_word_mix {v w : List ι} (hv : v ≠ []) (hw : w ≠ []) (h : ∀ i ∈ v, i ∉ w)
    (x : Expr ι) {a b : ℝ} (ha hb hab) (y z : Expr ι) :
    a * d (word v x) (word w y) + b * d (word v x) (word w z) ≤
      d (word v x) (word w (mix a b ha hb hab y z)) := by
  by_contra! hlt
  have h1 : a * d (word v x) (word w y) + b * d (word v x) (word w z) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left (d_le_one (word v x) (word w y)) ha,
      mul_le_mul_of_nonneg_left (d_le_one (word v x) (word w z)) hb]
  obtain ⟨t, ht⟩ := exists_of_d_word_lt hv hw h h1 hlt
  rw [d_word_mix hv] at ht
  have h2 := mul_le_mul_of_nonneg_left (d_word_word_le (v := v) (w := w) x y t) ha
  have h3 := mul_le_mul_of_nonneg_left (d_word_word_le (v := v) (w := w) x z t) hb
  have h4 : a * (d x (word w t) + d (word v t) y) + b * (d x (word w t) + d (word v t) z) =
      d x (word w t) + (a * d (word v t) y + b * d (word v t) z) := by
    linear_combination (d x (word w t)) * hab
  linarith

/-- Concavity in the first variable. -/
lemma le_d_mix_word {v w : List ι} (hv : v ≠ []) (hw : w ≠ []) (h : ∀ i ∈ v, i ∉ w)
    (x : Expr ι) {a b : ℝ} (ha hb hab) (y z : Expr ι) :
    a * d (word v y) (word w x) + b * d (word v z) (word w x) ≤
      d (word v (mix a b ha hb hab y z)) (word w x) := by
  rw [d_comm (word v y), d_comm (word v z), d_comm (word v (mix _ _ _ _ _ _ _))]
  exact le_d_word_mix hw hv (fun i hi hi' ↦ h i hi' hi) x ha hb hab y z

/-! ### Atoms of an expression -/

/-- The atoms of an expression. -/
def leaves : Expr ι → Set (Expr ι)
  | base => {base}
  | u i x => {u i x}
  | mix _ _ _ _ _ x y => leaves x ∪ leaves y

lemma leaves_nonempty (x : Expr ι) : (leaves x).Nonempty := by
  induction x with
  | base => exact ⟨_, rfl⟩
  | u i x => exact ⟨_, rfl⟩
  | mix a b ha hb h x y hx _ => exact hx.mono subset_union_left

/-- The number of symbols. -/
def size : Expr ι → ℕ
  | base => 1
  | u _ x => size x + 1
  | mix _ _ _ _ _ x y => size x + size y + 1

lemma size_word (w : List ι) (x : Expr ι) : size (word w x) = w.length + size x := by
  induction w with
  | nil => simp [word]
  | cons i w ih => simp only [word, size, ih, List.length_cons]; omega

lemma size_leaf {x a : Expr ι} (h : a ∈ leaves x) : size a ≤ size x := by
  induction x with
  | base => rw [mem_singleton_iff.1 h]
  | u i x => rw [mem_singleton_iff.1 h]
  | mix _ _ _ _ _ x y hx hy =>
    rcases h with h | h
    · have := hx h; simp only [size]; omega
    · have := hy h; simp only [size]; omega

lemma ext_mono {F G : Expr ι → ℝ} {x : Expr ι} (h : ∀ a ∈ leaves x, F a ≤ G a) :
    ext F x ≤ ext G x := by
  induction x with
  | base => exact h _ rfl
  | u i x => exact h _ rfl
  | mix a b ha hb _ x y hx hy =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hx fun c hc ↦ h c (Or.inl hc)) ha)
      (mul_le_mul_of_nonneg_left (hy fun c hc ↦ h c (Or.inr hc)) hb)

lemma ext_affine {G : Expr ι → ℝ}
    (h : ∀ a b ha hb hab x y, G (mix a b ha hb hab x y) = a * G x + b * G y) (x : Expr ι) :
    ext G x = G x := by
  induction x with
  | base => rfl
  | u i x => rfl
  | mix a b ha hb hab x y hx hy => rw [h, ← hx, ← hy]; rfl

lemma exists_word (x : Expr ι) : ∃ w z, x = word w z ∧
    (z = base ∨ ∃ a b ha hb h y y', z = mix a b ha hb h y y') := by
  induction x with
  | base => exact ⟨[], _, rfl, Or.inl rfl⟩
  | u i x ih =>
    obtain ⟨w, z, rfl, hz⟩ := ih
    exact ⟨i :: w, z, rfl, hz⟩
  | mix a b ha hb h x y _ _ => exact ⟨[], _, rfl, Or.inr ⟨a, b, ha, hb, h, x, y, rfl⟩⟩

/-! ### The main estimate -/

variable [Fintype ι] [DecidableEq ι]

/-- The sum of the distances from `u i x` to `y`. -/
def total (x y : Expr ι) : ℝ := ∑ i, d (u i x) y

/-- The estimate for a value of a single operation follows from the estimate for atoms.  This is a
duality argument: the atoms define a test function. -/
theorem total_of_leaves {j : ι} {α β : Expr ι}
    (H : ∀ a ∈ leaves α, ∀ b ∈ leaves β, (Fintype.card ι : ℝ) - 1 ≤ total a (u j b)) :
    (Fintype.card ι : ℝ) - 1 ≤ total α (u j β) := by
  by_contra! hlt
  -- the indices with small distances
  let t : ι → ℝ := fun i ↦ d (u i α) (u j β)
  let A : Finset ι := (univ.erase j).filter fun i ↦ t i < 1
  have hA : ∀ i ∈ A, i ≠ j ∧ t i < 1 := fun i hi ↦ by
    simpa [A] using hi
  -- a splitting of the sums
  have split : ∀ f : ι → ℝ, ∑ i, f i = f j + (∑ i ∈ A, f i +
      ∑ i ∈ (univ.erase j).filter (fun i ↦ ¬ t i < 1), f i) := by
    intro f
    rw [← Finset.add_sum_erase _ f (mem_univ j), Finset.sum_filter_add_sum_filter_not]
  have hcard : (Fintype.card ι : ℝ) = 1 + (A.card +
      ((univ.erase j).filter (fun i ↦ ¬ t i < 1)).card) := by
    simpa using split fun _ ↦ (1 : ℝ)
  set B : Finset ι := (univ.erase j).filter (fun i ↦ ¬ t i < 1) with hB
  have hB1 : ∑ i ∈ B, t i = B.card := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro i hi
      rw [hB, Finset.mem_filter] at hi
      exact le_antisymm (d_le_one _ _) (not_lt.1 hi.2)
  have h1 : d α β + ∑ i ∈ A, t i < A.card := by
    have h2 : total α (u j β) = t j + (∑ i ∈ A, t i + ∑ i ∈ B, t i) := split t
    have h3 : t j = d α β := d_u j α β
    rw [h2, h3, hB1] at hlt
    linarith
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ d α β + ∑ i ∈ A, (t i + δ) < A.card := by
    refine ⟨(A.card - (d α β + ∑ i ∈ A, t i)) / (A.card + 1), by
      apply div_pos <;> [linarith; positivity], ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    set s := d α β + ∑ i ∈ A, t i
    have h4 : (A.card : ℝ) * ((A.card - s) / (A.card + 1)) < A.card - s := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hz : ∀ i ∈ A, ∃ z, d α (u j z) + d (u i z) β < t i + δ := by
    intro i hi
    obtain ⟨z, hz⟩ := exists_of_d_lt (hA i hi).1 (r := min 1 (t i + δ)) (min_le_left _ _)
      (lt_min (hA i hi).2 (by linarith))
    exact ⟨z, hz.trans_le (min_le_right _ _)⟩
  choose! z hz using hz
  let g : Expr ι → ℝ := fun a ↦ ∑ i ∈ A, d a (u j (z i))
  let h : Expr ι → ℝ := fun b ↦ ∑ i ∈ A, d (u i (z i)) b
  have hsum : d α β + g α + h β < A.card := by
    refine lt_of_le_of_lt ?_ hδ'
    rw [add_assoc, ← Finset.sum_add_distrib]
    exact add_le_add_right (Finset.sum_le_sum fun i hi ↦ (hz i hi).le) _
  -- the estimate for atoms
  have hatom : ∀ a ∈ leaves α, ∀ b ∈ leaves β, (A.card : ℝ) - g a ≤ d a b + h b := by
    intro a ha b hb
    have h2 := H a ha b hb
    have h3 : total a (u j b) = d (u j a) (u j b) + (∑ i ∈ A, d (u i a) (u j b) +
      ∑ i ∈ B, d (u i a) (u j b)) := split fun i ↦ d (u i a) (u j b)
    have h4 : ∑ i ∈ B, d (u i a) (u j b) ≤ B.card := by
      refine (Finset.sum_le_sum fun i _ ↦ d_le_one (u i a) (u j b)).trans ?_
      simp
    have h5 : ∑ i ∈ A, d (u i a) (u j b) ≤ g a + h b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ d_word_word_le (v := [i]) (w := [j]) a b (z i)
    rw [h3, d_u] at h2
    linarith
  -- the test function
  have hh : ∀ b, 0 ≤ h b := fun b ↦ Finset.sum_nonneg fun _ _ ↦ d_nonneg _ _
  let F : Expr ι → ℝ := fun c ↦ ⨅ b : leaves β, d c b + h b
  have : Nonempty (leaves β) := (leaves_nonempty β).to_subtype
  have hF0 : ∀ c, 0 ≤ F c := fun c ↦
    Real.iInf_nonneg fun b ↦ add_nonneg (d_nonneg _ _) (hh _)
  have hFle : ∀ c, ∀ b ∈ leaves β, F c ≤ d c b + h b := fun c b hb ↦
    ciInf_le (f := fun b : leaves β ↦ d c b + h b)
      ⟨0, by rintro _ ⟨b, rfl⟩; exact add_nonneg (d_nonneg _ _) (hh _)⟩ ⟨b, hb⟩
  have hFL : ∀ c c', F c ≤ F c' + d c c' := by
    intro c c'
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun b ↦ ?_
    linarith [hFle c b b.2, d_triangle c c' b]
  let m : ℝ := ⨅ c, F c
  have hm : ∀ c, m ≤ F c := fun c ↦ ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact hF0 c⟩ c
  have hm' : ∀ c, F c - 1 ≤ m := fun c ↦ le_ciInf fun c' ↦ by
    linarith [hFL c c', d_le_one c c']
  let G : Expr ι → ℝ := fun c ↦ F c - m
  have hG : G ∈ cube := fun c ↦ ⟨sub_nonneg.2 (hm c), by linarith [hm' c]⟩
  have hGL : ∀ c c', |G c - G c'| ≤ d c c' := by
    intro c c'
    have h2 := hFL c c'
    have h3 := hFL c' c
    rw [d_comm c' c] at h3
    rw [abs_le]
    constructor <;> simp only [G] <;> linarith
  have key := ext_sub_le hG (fun i k x ↦ by
      have h2 := hGL (u i (u k x)) (u k (u i x))
      rw [d_u_u] at h2
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h2))
    (fun i x y ↦ by have h2 := hGL (u i x) (u i y); rwa [d_u] at h2) α β
  -- comparison with affine functions
  have k1 : (A.card : ℝ) - g α - m ≤ ext G α := by
    rw [← ext_affine (G := fun a ↦ (A.card : ℝ) - g a - m)]
    · refine ext_mono fun a ha ↦ sub_le_sub_right (le_ciInf fun b : leaves β ↦ hatom a ha b b.2) _
    · intro a b ha hb hab x y
      have : g (mix a b ha hb hab x y) = a * g x + b * g y := by
        simp only [g, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [d_comm, d_u_mix, d_comm x, d_comm y]
      rw [this]
      linear_combination (m - (A.card : ℝ)) * hab
  have k2 : ext G β ≤ h β - m := by
    rw [← ext_affine (G := fun b ↦ h b - m)]
    · refine ext_mono fun b hb ↦ sub_le_sub_right ?_ _
      simpa using hFle b b hb
    · intro a b ha hb hab x y
      have : h (mix a b ha hb hab x y) = a * h x + b * h y := by
        simp only [h, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ d_u_mix _ _ _ _ _ _ _
      rw [this]
      linear_combination m * hab
  have k3 := (abs_le.1 key).2
  linarith

omit [DecidableEq ι] in
lemma total_mix (x : Expr ι) {a b : ℝ} (ha hb hab) (y z : Expr ι) :
    total x (mix a b ha hb hab y z) = a * total x y + b * total x z := by
  simp only [total, d_u_mix, Finset.sum_add_distrib, Finset.mul_sum]

omit [DecidableEq ι] in
lemma total_base (x : Expr ι) : total x base = Fintype.card ι := by simp [total, d_u_base]

/-- Common operations can be removed. -/
lemma total_erase {l : ι} {v w : List ι} (hv : l ∈ v) (hw : l ∈ w) (α β : Expr ι) :
    total (word v α) (word w β) = total (word (v.erase l) α) (word (w.erase l) β) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [d_congr_right (d_word_erase hw β), d_congr_left ((d_u i _ _).trans (d_word_erase hv α)),
    d_congr_left (d_u_u i l _), d_u]

omit [Fintype ι] in
/-- A term of the sum for an operation which occurs in the word on the right. -/
lemma d_u_word {i : ι} {w : List ι} (hi : i ∈ w) (x β : Expr ι) :
    d (u i x) (word w β) = d x (word (w.erase i) β) := by
  rw [d_congr_right (d_word_erase hi β), d_u]

/-- If all terms with at most one exception are equal to one, then the estimate holds. -/
lemma card_sub_one_le_of (j : ι) {x y : Expr ι} (h : ∀ i, i ≠ j → d (u i x) y = 1) :
    (Fintype.card ι : ℝ) - 1 ≤ total x y := by
  rw [total, ← Finset.add_sum_erase _ _ (mem_univ j),
    Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ)) fun i hi ↦ h i (Finset.ne_of_mem_erase hi)]
  have h1 : ((univ.erase j).card : ℝ) = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ j), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨j⟩), Nat.cast_one]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, h1]
  linarith [d_nonneg (u j x) y]

/-- The estimate is stable under convex combinations. -/
lemma card_sub_one_le_mix {a b s t r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hs : r ≤ s) (ht : r ≤ t) : r ≤ a * s + b * t := by
  calc r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)

/-- **The main estimate.** -/
theorem card_sub_one_le_total [Nonempty ι] (x y : Expr ι) :
    (Fintype.card ι : ℝ) - 1 ≤ total x y := by
  induction h : size x + size y using Nat.strong_induction_on generalizing x y with
  | _ n ih =>
  subst h
  obtain ⟨v, α, rfl, hα⟩ := exists_word x
  obtain ⟨w, β, rfl, hβ⟩ := exists_word y
  -- common operations
  by_cases hvw : ∃ l ∈ v, l ∈ w
  · obtain ⟨l, hv, hw⟩ := hvw
    rw [total_erase hv hw]
    refine ih _ ?_ _ _ rfl
    have h1 := List.length_erase_of_mem hv
    have h2 := List.length_pos_of_mem hv
    have h3 := List.length_erase_of_mem hw
    simp only [size_word]; omega
  push Not at hvw
  rcases eq_or_ne w [] with rfl | hw
  · -- the point `y` is the symbol or a mixture
    rcases hβ with rfl | ⟨a, b, ha, hb, hab, y1, y2, rfl⟩
    · change _ ≤ total _ base
      rw [total_base]; linarith
    · change _ ≤ total _ (mix a b ha hb hab y1 y2)
      rw [total_mix]
      refine card_sub_one_le_mix ha hb hab (ih _ ?_ _ _ rfl) (ih _ ?_ _ _ rfl) <;>
        simp only [size_word, size] <;> omega
  -- each term, for operations outside and inside the word `w`
  have hout : ∀ i, i ∉ w → ∀ k ∈ i :: v, k ∉ w := by
    intro i hi k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hi
    · exact hvw k hk
  have hin : ∀ i, ∀ k ∈ v, k ∉ w.erase i := fun i k hk hk' ↦ hvw k hk (List.mem_of_mem_erase hk')
  rcases eq_or_ne v [] with rfl | hv
  · change _ ≤ total α _
    rcases hα with rfl | ⟨a, b, ha, hb, hab, x1, x2, rfl⟩
    · -- the point `x` is the symbol
      obtain ⟨j, w, rfl⟩ := List.exists_cons_of_ne_nil hw
      refine card_sub_one_le_of j fun i hij ↦ ?_
      by_cases hi : i ∈ j :: w
      · have h1 : (j :: w).erase i ≠ [] := by
          rw [List.erase_cons_tail (by simpa using hij.symm)]; exact List.cons_ne_nil _ _
        rw [d_u_word hi, d_comm, d_word_base h1]
      · exact d_word_base_word (v := [i]) (List.cons_ne_nil _ _) hw (hout i hi) β
    · -- the point `x` is a mixture
      by_cases hw1 : ∃ j, w = [j]
      · obtain ⟨j, rfl⟩ := hw1
        refine total_of_leaves fun c hc e he ↦ ih _ ?_ _ _ rfl
        have h1 : size c ≤ size x1 + size x2 := by
          rcases hc with hc | hc
          · have := size_leaf hc; omega
          · have := size_leaf hc; omega
        have h2 : size e ≤ size β := size_leaf he
        simp only [word, size]; omega
      · have h1 : ∀ i ∈ w, w.erase i ≠ [] := by
          intro i hi h
          have h2 := List.length_erase_of_mem hi
          rw [h, List.length_nil] at h2
          have h3 : w.length = 1 := by have := List.length_pos_of_mem hi; omega
          exact hw1 (List.length_eq_one_iff.1 h3)
        have h2 : a * total x1 (word w β) + b * total x2 (word w β) ≤
            total (mix a b ha hb hab x1 x2) (word w β) := by
          simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i ∈ w
          · rw [d_u_word hi, d_u_word hi, d_u_word hi, d_comm x1, d_comm x2,
              d_comm (mix _ _ _ _ _ _ _), d_word_mix (h1 i hi)]
          · exact le_d_mix_word (v := [i]) (List.cons_ne_nil _ _) hw (hout i hi) β ha hb hab x1 x2
        refine (card_sub_one_le_mix ha hb hab (ih _ ?_ _ _ rfl) (ih _ ?_ _ _ rfl)).trans h2 <;>
          simp only [size_word, size] <;> omega
  · rcases hβ with rfl | ⟨a, b, ha, hb, hab, y1, y2, rfl⟩
    · -- all terms are equal to one
      obtain ⟨j⟩ := ‹Nonempty ι›
      refine card_sub_one_le_of j fun i _ ↦ ?_
      by_cases hi : i ∈ w
      · rw [d_u_word hi]
        rcases eq_or_ne (w.erase i) [] with h1 | h1
        · rw [h1]; exact d_word_base hv α
        · rw [d_comm]
          exact d_word_base_word h1 hv (fun k hk hk' ↦ hin i k hk' hk) α
      · rw [d_comm]
        exact d_word_base_word (w := i :: v) hw (List.cons_ne_nil _ _)
          (fun k hk hk' ↦ hout i hi k hk' hk) α
    · -- concavity in the second variable
      have h2 : a * total (word v α) (word w y1) + b * total (word v α) (word w y2) ≤
          total (word v α) (word w (mix a b ha hb hab y1 y2)) := by
        simp only [total, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i ∈ w
        · rw [d_u_word hi, d_u_word hi, d_u_word hi]
          rcases eq_or_ne (w.erase i) [] with h1 | h1
          · rw [h1]; exact (d_word_mix hv α ha hb hab y1 y2).ge
          · exact le_d_word_mix hv h1 (hin i) α ha hb hab y1 y2
        · exact le_d_word_mix (v := i :: v) (List.cons_ne_nil _ _) hw (hout i hi) α ha hb hab y1 y2
      refine (card_sub_one_le_mix ha hb hab (ih _ ?_ _ _ rfl) (ih _ ?_ _ _ rfl)).trans h2 <;>
        simp only [size_word, size] <;> omega

end Expr

end BaillonL1
