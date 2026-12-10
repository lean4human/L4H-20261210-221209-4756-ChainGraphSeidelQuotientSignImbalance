import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    ∃ (k : ℕ) (s t : Fin k → ℕ),
      1 ≤ k ∧ (∀ i : Fin k, 1 ≤ s i ∧ 1 ≤ t i) ∧
        (let Q : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
           Matrix.of fun row col =>
             match row, col with
             | Sum.inl i, Sum.inl j => (s j : ℝ) - (if i = j then 1 else 0)
             | Sum.inr i, Sum.inr j => (t j : ℝ) - (if i = j then 1 else 0)
             | Sum.inl i, Sum.inr j => if i ≤ j then -(t j : ℝ) else (t j : ℝ)
             | Sum.inr i, Sum.inl j => if j ≤ i then -(s j : ℝ) else (s j : ℝ)
         let roots := Q.charpoly.roots
         (roots.filter (fun x => 0 < x)).card ≠ (roots.filter (fun x => x < 0)).card)
