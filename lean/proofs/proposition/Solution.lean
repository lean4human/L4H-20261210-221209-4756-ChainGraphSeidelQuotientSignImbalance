import Target
import Chain.Forms
import Chain.Inertia

open Chain Matrix

private theorem scaled_counts {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hk : Fintype.card ι = k+k)
    (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (P N : (Fin k → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hp : ∀ x, 0 ≤ P x ⬝ᵥ (B *ᵥ P x)) (hz : ∀ x, B *ᵥ P x = 0 → x = 0)
    (hn : ∀ x, x ≠ 0 → N x ⬝ᵥ (B *ᵥ N x) < 0) :
    let Q := B * diagonal w * diagonal w
    (Q.charpoly.roots.filter (fun x => 0 < x)).card =
      (Q.charpoly.roots.filter (fun x => x < 0)).card := by
  let D := diagonal w
  let E := diagonal fun i => (w i)⁻¹
  let M := D * B * D
  have de : D * E = 1 := by
    unfold D E
    rw [diagonal_mul_diagonal]
    simp [hw]
  have ed : E * D = 1 := by
    unfold D E
    rw [diagonal_mul_diagonal]
    simp [hw]
  have hd : Dᵀ = D := diagonal_transpose _
  have hm : M.IsHermitian := by
    have hh : Dᴴ = D := by rw [conjTranspose_eq_transpose_of_trivial, hd]
    unfold IsHermitian M
    rw [conjTranspose_mul, conjTranspose_mul, hh, hB.eq, Matrix.mul_assoc]
  let T := Matrix.mulVecLin E
  have act (x) : M *ᵥ (T x) = D *ᵥ (B *ᵥ x) := by
    change (D * B * D) *ᵥ (E *ᵥ x) = _
    rw [mulVec_mulVec, Matrix.mul_assoc, de, mul_one, ← mulVec_mulVec]
  have form (x) : T x ⬝ᵥ (M *ᵥ T x) = x ⬝ᵥ (B *ᵥ x) := by
    rw [act, dotProduct_mulVec]
    have h : T x ᵥ* D = x := by
      calc
        _ = T x ᵥ* Dᵀ := by rw [hd]
        _ = D *ᵥ (E *ᵥ x) := vecMul_transpose D (T x)
        _ = x := by rw [mulVec_mulVec, de, one_mulVec]
    rw [h]
  have hc : (B * D * D).charpoly = M.charpoly := by
    rw [charpoly_mul_comm, ← Matrix.mul_assoc]
  change ((B * D * D).charpoly.roots.filter _).card = ((B * D * D).charpoly.roots.filter _).card
  rw [hc]
  refine equal_counts hk hm (T.comp P) (T.comp N) ?_ ?_ ?_
  · intro x
    rw [LinearMap.comp_apply, form]
    exact hp x
  · intro x h
    rw [LinearMap.comp_apply, act] at h
    apply hz
    have e := congrArg (fun v => E *ᵥ v) h
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, ed, one_mul, mulVec_zero] using e
  · intro x hx
    rw [LinearMap.comp_apply, form]
    exact hn x hx

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  rintro ⟨k, s, t, hk, hst, hne⟩
  let w : Fin k ⊕ Fin k → ℝ := Sum.elim (fun i => Real.sqrt (s i)) (fun j => Real.sqrt (t j))
  have hs (i) : 0 < (s i : ℝ) := by exact_mod_cast (hst i).1
  have ht (i) : 0 < (t i : ℝ) := by exact_mod_cast (hst i).2
  have hw : ∀ i, w i ≠ 0 := by
    rintro (i|i)
    · exact (Real.sqrt_pos.mpr (hs i)).ne'
    · exact (Real.sqrt_pos.mpr (ht i)).ne'
  obtain ⟨P, N, hp, hz, hn⟩ := spaces s t hk hst
  let Q : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
    Matrix.of fun row col =>
      match row, col with
      | Sum.inl i, Sum.inl j => (s j : ℝ) - (if i = j then 1 else 0)
      | Sum.inr i, Sum.inr j => (t j : ℝ) - (if i = j then 1 else 0)
      | Sum.inl i, Sum.inr j => if i ≤ j then -(t j : ℝ) else (t j : ℝ)
      | Sum.inr i, Sum.inl j => if j ≤ i then -(s j : ℝ) else (s j : ℝ)
  have he : Q = base s t * diagonal w * diagonal w := by
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    ext i j
    cases i <;> cases j <;>
      simp only [Q, base, of_apply, mul_diagonal, w, Sum.elim_inl, Sum.elim_inr,
        Real.mul_self_sqrt (hs _).le, Real.mul_self_sqrt (ht _).le] <;>
      split <;> simp [sub_mul, (hs _).ne', (ht _).ne']
  apply hne
  change (Q.charpoly.roots.filter (fun x => 0 < x)).card =
    (Q.charpoly.roots.filter (fun x => x < 0)).card
  rw [he]
  exact scaled_counts (by simp) _ (herm s t) w hw P N hp hz hn
