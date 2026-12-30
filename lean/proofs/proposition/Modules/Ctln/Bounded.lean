import Mathlib
open Polynomial Finset Matrix
open scoped BigOperators
namespace CTLN
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma det_one_sub (B : Matrix V V ℂ) (z : ℂ) : (1 - z • B).det = (B.charpoly.roots.map fun r => 1 - z * r).prod := by
  have hsp : B.charpoly.Splits := IsAlgClosed.splits _
  have hcard : Multiset.card B.charpoly.roots = Fintype.card V := by
    rw [← hsp.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim]
  by_cases hz : z = 0
  · subst hz; simp
  · have h1 : (1 - z • B) = z • (Matrix.scalar V z⁻¹ - B) := by
      ext i j; by_cases h : i = j
      · subst h; simp; field_simp
      · simp [h]
    rw [h1, det_smul, ← Matrix.eval_charpoly]
    have h2 : B.charpoly.eval z⁻¹ = (B.charpoly.roots.map fun r => z⁻¹ - r).prod := by
      conv_lhs => rw [hsp.eq_prod_roots_of_monic B.charpoly_monic]
      rw [eval_multiset_prod, Multiset.map_map]; simp
    rw [h2, ← hcard]
    have h3 : (fun r => 1 - z * r) = fun r : ℂ => z * (z⁻¹ - r) := by ext r; field_simp
    rw [h3, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

lemma prod_exp (s : Multiset ℂ) : ∃ R : ℂ[X], ∀ w : ℂ, (s.map fun r => 1 - w * r^2).prod = 1 - w * (s.map fun r => r^2).sum + w^2 * R.eval w := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, fun w => by simp⟩
  | cons a s ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨C (a^2 * (s.map fun r => r^2).sum) + (1 - X * C (a^2)) * R, fun w => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, hR, Multiset.map_cons, Multiset.sum_cons]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X]; ring

lemma trace_sq (B : Matrix V V ℂ) : (B * B).trace = (B.charpoly.roots.map fun r => r^2).sum := by
  obtain ⟨R, hR⟩ := prod_exp B.charpoly.roots
  set S := (B.charpoly.roots.map fun r => r^2).sum
  have key : ∀ z : ℂ, (1 + (-(z^2)) • (B*B)).det = 1 - z^2 * S + (z^2)^2 * R.eval (z^2) := by
    intro z
    have h1 : 1 + (-(z^2)) • (B*B) = (1 - z • B) * (1 - (-z) • B) := by
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    rw [h1, det_mul, det_one_sub, det_one_sub, ← Multiset.prod_map_mul, ← hR]
    congr 1; apply Multiset.map_congr rfl; intro r _; ring
  set r := (det (1 + (X : ℂ[X]) • (B*B).map C)).divX.divX
  have hp : (X : ℂ[X]) * (C (S - (B*B).trace) + X * (r.comp (-X) - R)) = 0 := by
    apply Polynomial.funext; intro w
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
    have := key z
    rw [hz, Matrix.det_one_add_smul] at this
    simp only [eval_mul, eval_X, eval_add, eval_C, eval_sub, eval_comp, eval_neg, eval_zero]
    linear_combination this
  have h2 := (mul_eq_zero.mp hp).resolve_left X_ne_zero
  have h3 := congrArg (eval 0) h2
  simp at h3
  linear_combination -h3

lemma re_bound (s : Multiset ℂ) (h : ∀ r ∈ s, 0 < r.re) : 0 ≤ s.sum.re ∧ ((s.map fun r => r^2).sum).re ≤ s.sum.re^2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    have h3 := h a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
    simp only [Complex.add_re, sq, Complex.mul_re] at h2 ⊢
    constructor
    · linarith
    · nlinarith [mul_self_nonneg a.im, mul_nonneg h1 h3.le]

lemma trace_ineq (A : Matrix V V ℝ) (h : ∀ z : ℂ, z.re ≤ 0 → (z • (1 : Matrix V V ℂ) - A.map Complex.ofReal).det ≠ 0) :
    (A * A).trace ≤ A.trace^2 := by
  set B := A.map Complex.ofReal with hB
  have hr : ∀ r ∈ B.charpoly.roots, 0 < r.re := by
    intro r hr
    by_contra hc; push Not at hc
    have h1 := isRoot_of_mem_roots hr
    rw [IsRoot, Matrix.eval_charpoly] at h1
    apply h r hc
    rw [← h1]; congr 2; ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have h2 := (re_bound _ hr).2
  rw [← trace_sq, ← Matrix.trace_eq_sum_roots_charpoly] at h2
  have e1 : (B * B).trace = ((A*A).trace : ℂ) := by
    simp [hB, Matrix.trace, Matrix.mul_apply]
  have e2 : B.trace = (A.trace : ℂ) := by simp [hB, Matrix.trace]
  rw [e1, e2] at h2; simpa using h2

/-- crude upper bound for the ratio of a stable non-clique network -/
theorem ratio_le (N : Matrix V V ℝ) (hN : ∀ i j, N i j = 0 ∨ N i j = 1) (hd : ∀ i, N i i = 0) (hne : ∃ i j, i ≠ j ∧ N i j = 1)
    (ε δ : ℝ) (he : 0 < ε) (he1 : ε < 1) (hδ : 0 < δ)
    (h : ∀ z : ℂ, z.re ≤ 0 → (z • (1 : Matrix V V ℂ) - (ε • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N).map Complex.ofReal).det ≠ 0) :
    δ * (1 - ε) / ε ≤ 2 * (Fintype.card V : ℝ)^2 := by
  set A := ε • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N with hA
  have h1 := trace_ineq A h
  have hAe : ∀ i j, A i j = (if i = j then ε else 0) + (1 - ε) + (δ + ε) * N i j := by
    intro i j; simp [hA, Matrix.one_apply]
  have hlow : ∀ i j, 1 - ε ≤ A i j := by
    intro i j; rw [hAe]
    have : 0 ≤ (δ+ε) * N i j := by rcases hN i j with h | h <;> rw [h] <;> linarith
    split_ifs <;> linarith
  have ht : A.trace = Fintype.card V := by
    simp only [Matrix.trace, Matrix.diag_apply, hAe, hd]; simp
  have ht2 : (A*A).trace = ∑ p : V × V, A p.1 p.2 * A p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Fintype.sum_prod_type]
  obtain ⟨i, j, hij, h2⟩ := hne
  have h3 : (1-ε)*(δ+ε) ≤ ∑ p : V × V, (A p.1 p.2 * A p.2 p.1 - (1-ε)^2) := by
    refine le_trans ?_ (single_le_sum (f := fun p : V × V => A p.1 p.2 * A p.2 p.1 - (1-ε)^2) (fun p _ => ?_) (mem_univ (i,j)))
    · have a1 : A i j = 1 + δ := by rw [hAe, if_neg hij, h2]; ring
      have a2 := hlow j i
      simp only; rw [a1]
      have : (1+δ)*(1-ε) ≤ (1+δ) * A j i := by gcongr
      nlinarith
    · have := mul_le_mul (hlow p.1 p.2) (hlow p.2 p.1) (by linarith) (by linarith [hlow p.1 p.2])
      show 0 ≤ A p.1 p.2 * A p.2 p.1 - (1-ε)^2; nlinarith
  rw [sum_sub_distrib, ← ht2] at h3
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul] at h3
  push_cast at h3
  rw [ht] at h1
  rw [div_le_iff₀ he]
  set c := (Fintype.card V : ℝ)
  have hc : 0 ≤ c^2 := by positivity
  nlinarith [mul_nonneg hc (sq_nonneg ε)]
end CTLN
