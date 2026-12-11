import Mathlib

open scoped Matrix

def wishpool_target_prop : Prop :=
  let hasWitness (n : ℕ) (q : ℝ) : Prop :=
    1 < q ∧
      ∃ N : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j, N i j = 0 ∨ N i j = 1) ∧
        (∀ i, N i i = 0) ∧
        (∃ i j, i ≠ j ∧ N i j = 1) ∧
        ∃ ε δ : ℝ,
          0 < ε ∧ ε < 1 ∧ 0 < δ ∧ ε < δ / (1 + δ) ∧
          δ * (1 - ε) / ε = q ∧
          let A : Matrix (Fin n) (Fin n) ℝ :=
            ε • (1 : Matrix (Fin n) (Fin n) ℝ) +
              Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N
          (∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 1) ∧
          (∀ z : ℂ, z.re ≤ 0 →
            (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal).det ≠ 0) ∧
          (∀ s : Finset (Fin n), s.Nonempty →
            let B : Matrix ↥s ↥s ℝ :=
              A.submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)
            B.det ≠ 0 ∧ ∀ j : ↥s, (B.updateCol j (fun _ => 1)).det ≠ 0)
  let threshold (n : ℕ) : ℝ :=
    let ratios : Set ℝ := {q | hasWitness n q}
    @ite ℝ ratios.Nonempty (Classical.propDecidable ratios.Nonempty) (sSup ratios) 1
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    c * Real.sqrt (n : ℝ) ≤ threshold n
