import Mathlib

open Finset Matrix

namespace Chain

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

private noncomputable def coords (h : M.IsHermitian) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  Matrix.mulVecLin (star (h.eigenvectorUnitary : Matrix ι ι ℝ))

private theorem expand_form (h : M.IsHermitian) (x : ι → ℝ) (d : ℝ) :
    d * (x ⬝ᵥ (M *ᵥ x)) =
      ∑ i, (d * h.eigenvalues i) * (coords h x i)^2 := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have fact : M = U * diagonal h.eigenvalues * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using h.spectral_theorem
  have flip : x ᵥ* U = coords h x := by
    change x ᵥ* U = star U *ᵥ x
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← vecMul_transpose]
    simp
  conv_lhs => rw [fact, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, flip]
  change d * (coords h x ⬝ᵥ (diagonal h.eigenvalues *ᵥ coords h x)) = _
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulVec, dotProduct, diagonal_apply]
  ring

private theorem count_lb {k : ℕ} (h : M.IsHermitian) (d : ℝ) (hd : d ≠ 0)
    (T : (Fin k → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hT : ∀ x, 0 ≤ d * (T x ⬝ᵥ (M *ᵥ T x)))
    (hz : ∀ x, M *ᵥ T x = 0 → x = 0) :
    k ≤ (univ.filter fun i => 0 < d * h.eigenvalues i).card := by
  let I := univ.filter fun i => 0 < d * h.eigenvalues i
  let f : (Fin k → ℝ) →ₗ[ℝ] (I → ℝ) :=
    LinearMap.pi fun i : I => (LinearMap.proj i.val).comp ((coords h).comp T)
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply hz
    have van (i : ι) (hi : 0 < d * h.eigenvalues i) : coords h (T x) i = 0 :=
      congrFun hx ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let term (i : ι) := d * h.eigenvalues i * (coords h (T x) i)^2
    have hn (i) (_ : i ∈ univ) : term i ≤ 0 := by
      by_cases hp : 0 < d * h.eigenvalues i
      · simp [term, van i hp]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (sq_nonneg _)
    have hp : 0 ≤ ∑ i, term i := (expand_form h (T x) d) ▸ hT x
    have hsum : ∑ i, term i = 0 := le_antisymm (sum_nonpos hn) hp
    have hdiag : diagonal h.eigenvalues *ᵥ coords h (T x) = 0 := by
      funext i
      have hi := (sum_eq_zero_iff_of_nonpos hn).mp hsum i (mem_univ _)
      simp only [term, mul_eq_zero, hd, false_or, sq_eq_zero_iff] at hi
      simp [mulVec, dotProduct, diagonal_apply, mul_eq_zero, hi]
    let U : Matrix ι ι ℝ := h.eigenvectorUnitary
    have fact : M = U * diagonal h.eigenvalues * star U := by
      simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using h.spectral_theorem
    rw [fact, ← mulVec_mulVec, ← mulVec_mulVec]
    change U *ᵥ (diagonal h.eigenvalues *ᵥ coords h (T x)) = _
    rw [hdiag, mulVec_zero]
  simpa only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe, I] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem equal_counts {k : ℕ} (hi : Fintype.card ι = k + k) (h : M.IsHermitian)
    (P N : (Fin k → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hp : ∀ x, 0 ≤ P x ⬝ᵥ (M *ᵥ P x)) (hz : ∀ x, M *ᵥ P x = 0 → x = 0)
    (hn : ∀ x, x ≠ 0 → N x ⬝ᵥ (M *ᵥ N x) < 0) :
    (M.charpoly.roots.filter (fun x => 0 < x)).card =
      (M.charpoly.roots.filter (fun x => x < 0)).card := by
  have p := count_lb h 1 one_ne_zero P (by simpa using hp) hz
  have n := count_lb h (-1) (by norm_num) N (by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    simpa using (hn x hx).le) (by
    intro x hx
    by_contra h0
    have neg := hn x h0
    simp [hx] at neg)
  simp only [one_mul, neg_one_mul, neg_pos] at p n
  have total := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => 0 < h.eigenvalues i)
  rw [card_univ, hi] at total
  have less : (univ.filter fun i => h.eigenvalues i < 0).card ≤
      (univ.filter fun i => ¬0 < h.eigenvalues i).card :=
    card_le_card (fun _ hlt => mem_filter.mpr
      ⟨mem_univ _, not_lt_of_ge (mem_filter.mp hlt).2.le⟩)
  have eq : (univ.filter fun i => 0 < h.eigenvalues i).card =
      (univ.filter fun i => h.eigenvalues i < 0).card := by omega
  rw [h.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, Finset.card_def, Finset.filter_val] at eq ⊢
  exact eq

end Chain
