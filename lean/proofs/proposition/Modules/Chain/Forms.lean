import Mathlib

namespace Chain

open Matrix

variable {k : ℕ}

noncomputable def base (s t : Fin k → ℕ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.of fun row col =>
    match row, col with
    | Sum.inl i, Sum.inl j => 1 - (if i = j then 1 / (s j : ℝ) else 0)
    | Sum.inr i, Sum.inr j => 1 - (if i = j then 1 / (t j : ℝ) else 0)
    | Sum.inl i, Sum.inr j => if i ≤ j then -1 else 1
    | Sum.inr i, Sum.inl j => if j ≤ i then -1 else 1

theorem herm (s t : Fin k → ℕ) : (base s t).IsHermitian := by
  unfold IsHermitian
  ext i j
  cases i <;> cases j <;> simp [base] <;> split_ifs <;> grind

private lemma one_inv {a : ℕ} (h : 1 ≤ a) : 1 / (a : ℝ) ≤ 1 :=
  (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt h)).mpr (by exact_mod_cast h)

private def plusMap (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] ((Fin k ⊕ Fin k) → ℝ) where
  toFun x := Sum.elim x (fun i => -x i)
  map_add' x y := by ext i; cases i <;> simp [add_comm]
  map_smul' c x := by ext i; cases i <;> simp

private def minusMap (z : Fin k) : (Fin k → ℝ) →ₗ[ℝ] ((Fin k ⊕ Fin k) → ℝ) where
  toFun x := Sum.elim x (fun i => if i = z then ∑ j, x j else 0)
  map_add' x y := by
    ext i
    cases i with
    | inl i => rfl
    | inr i => by_cases hi : i = z <;> simp [hi, Finset.sum_add_distrib]
  map_smul' c x := by ext i; cases i <;> simp [Finset.mul_sum, mul_ite]

private lemma sides (s t : Fin k → ℕ) (x : Fin k → ℝ) (i : Fin k) :
    (base s t *ᵥ plusMap k x) (.inl i) - (base s t *ᵥ plusMap k x) (.inr i) =
    2 * (∑ j, x j) + (2 - 1 / (s i : ℝ) - 1 / (t i : ℝ)) * x i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, base, of_apply, plusMap,
    LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hsingle : (2 - 1 / (s i : ℝ) - 1 / (t i : ℝ)) * x i =
      ∑ j, if i = j then (2 - 1 / (s j : ℝ) - 1 / (t j : ℝ)) * x j else 0 := by simp
  rw [Finset.mul_sum, hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [h.ne,h.le,h.not_ge]; ring
  · subst j; simp; ring
  · simp [h.ne',h.le,h.not_ge]; ring

private lemma form_nonneg (s t : Fin k → ℕ) (hst : ∀ i, 1 ≤ s i ∧ 1 ≤ t i)
    (x : Fin k → ℝ) : 0 ≤ plusMap k x ⬝ᵥ (base s t *ᵥ plusMap k x) := by
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hh (i : Fin k) : plusMap k x (.inl i) *
      (base s t *ᵥ plusMap k x) (.inl i) +
      plusMap k x (.inr i) * (base s t *ᵥ plusMap k x) (.inr i) =
      x i * (2 * ∑ j, x j) + (2 - 1 / (s i : ℝ) - 1 / (t i : ℝ)) * x i ^ 2 := by
    change x i * _ + -x i * _ = _
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sides]
    ring
  simp_rw [hh]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_nonneg (by nlinarith [sq_nonneg (∑ j, x j)]) (Finset.sum_nonneg ?_)
  intro i _
  exact mul_nonneg (by linarith [one_inv (hst i).1, one_inv (hst i).2]) (sq_nonneg _)

private lemma form_ker (s t : Fin k → ℕ) (hst : ∀ i, 1 ≤ s i ∧ 1 ≤ t i)
    (x : Fin k → ℝ) (h : base s t *ᵥ plusMap k x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hx
  let U := Finset.univ.filter fun i => x i ≠ 0
  have hu : U.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  let i := U.max' hu
  have hix := (Finset.mem_filter.mp (U.max'_mem hu)).2
  have hrow := congrFun h (.inl i)
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, base, of_apply, plusMap,
    LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at hrow
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i] at hrow
  · simp only [ite_true, le_refl] at hrow
    have hpos : 0 < 2 - 1 / (s i : ℝ) := by linarith [one_inv (hst i).1]
    exact (mul_ne_zero hpos.ne' hix) (by linarith only [hrow])
  · intro j _ hji
    by_cases hj : x j = 0
    · simp [hj]
    have hlt : j < i := lt_of_le_of_ne
      (Finset.le_max' U j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)) hji
    simp [hlt.ne', hlt.not_ge]
  · simp

private lemma form_neg (s t : Fin k → ℕ) (z : Fin k) (hz : ∀ i : Fin k, i ≤ z)
    (hst : ∀ i, 1 ≤ s i ∧ 1 ≤ t i) (x : Fin k → ℝ) (hx : x ≠ 0) :
    minusMap z x ⬝ᵥ (base s t *ᵥ minusMap z x) < 0 := by
  have hleft (i : Fin k) :
      (base s t *ᵥ minusMap z x) (.inl i) = -(1/(s i : ℝ)) * x i := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, base, of_apply, minusMap,
      LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
    simp [sub_mul, ite_mul, mul_ite, Finset.sum_sub_distrib, hz]
    ring
  have hright :
      (base s t *ᵥ minusMap z x) (.inr z) = -(1/(t z : ℝ)) * ∑ j, x j := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, base, of_apply, minusMap,
      LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr]
    simp [mul_ite, hz]
    ring
  rw [dotProduct, Fintype.sum_sum_type]
  apply add_neg_of_neg_of_nonpos
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    apply Finset.sum_neg'
    · intro j _
      rw [hleft]
      change x j * _ ≤ 0
      rw [← mul_assoc, mul_comm (x j), mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (mul_self_nonneg _)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [hleft]
      change x i * _ < 0
      rw [← mul_assoc, mul_comm (x i), mul_assoc]
      have hs : (0 : ℝ) < (s i : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (hst i).1
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (mul_self_pos.mpr hi)
  · rw [Finset.sum_eq_single z]
    · rw [hright]
      change (if z = z then ∑ j, x j else 0) * _ ≤ 0
      rw [ite_eq_left rfl, ← mul_assoc, mul_comm (∑ j, x j), mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (mul_self_nonneg _)
    · intro i _ hi
      change (if i = z then ∑ j, x j else 0) * _ = 0
      simp [hi]
    · simp

theorem spaces (s t : Fin k → ℕ) (hk : 1 ≤ k) (hst : ∀ i, 1 ≤ s i ∧ 1 ≤ t i) :
    ∃ P N : (Fin k → ℝ) →ₗ[ℝ] ((Fin k ⊕ Fin k) → ℝ),
      (∀ x, 0 ≤ P x ⬝ᵥ (base s t *ᵥ P x)) ∧
      (∀ x, base s t *ᵥ P x = 0 → x = 0) ∧
      (∀ x, x ≠ 0 → N x ⬝ᵥ (base s t *ᵥ N x) < 0) := by
  let z : Fin k := ⟨k-1, by omega⟩
  exact ⟨plusMap k, minusMap z, form_nonneg s t hst, form_ker s t hst,
    form_neg s t z (by intro i; simp [z, Fin.le_def]; omega) hst⟩

end Chain
