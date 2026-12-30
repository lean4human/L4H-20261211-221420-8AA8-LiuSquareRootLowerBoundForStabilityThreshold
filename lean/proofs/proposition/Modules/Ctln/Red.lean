import Mathlib
open Matrix Finset Filter Topology
open scoped BigOperators
namespace CTLN
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the matrix `I - W` -/
def Amat (N : Matrix V V ℝ) (ε δ : ℝ) : Matrix V V ℝ :=
  ε • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => 1 - ε) + (δ + ε) • N

lemma Amat_mulVec (N : Matrix V V ℝ) (ε δ : ℝ) (x : V → ℝ) (i : V) :
    (Amat N ε δ *ᵥ x) i = ε * x i + (1-ε) * ∑ j, x j + (δ+ε) * (N *ᵥ x) i := by
  simp only [Amat, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp [mulVec, dotProduct, Finset.mul_sum]

/-- no approximate null-vectors with trace zero in the closed half plane -/
def NoBad (N : Matrix V V ℝ) (c : ℝ) : Prop :=
  ∀ (l : ℂ) (u : V → ℂ) (μ : ℂ), l.re ≤ -1/c → u ≠ 0 →
    (∀ i, ∑ j, (N i j : ℂ) * u j = l * u i + μ) → ∑ j, u j ≠ 0

/-- compactness: `NoBad` is stable under small perturbation -/
lemma noBad_pert [Nonempty V] (N : Matrix V V ℝ) (c : ℝ) (hc : 0 < c) (h : NoBad N c) :
    ∃ η > 0, ∀ (τ b : ℝ), 0 < τ → τ < η → |b - 1/c| < η → 0 < b →
      ∀ (l : ℂ) (u : V → ℂ) (μ : ℂ), l.re ≤ -b → u ≠ 0 →
        (∀ i, ∑ j, (N i j : ℂ) * u j = l * u i + μ) → ∑ j, u j ≠ -(τ:ℂ) * μ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ k : ℕ, ∃ (τ b : ℝ) (l : ℂ) (u : V → ℂ) (μ : ℂ), 0 < τ ∧ τ < 1/((k:ℝ)+1) ∧
      |b - 1/c| < 1/((k:ℝ)+1) ∧ 0 < b ∧ l.re ≤ -b ∧ ‖u‖ = 1 ∧
      (∀ i, ∑ j, (N i j : ℂ) * u j = l * u i + μ) ∧ ∑ j, u j = -(τ:ℂ) * μ := by
    intro k
    obtain ⟨τ, b, h1, h2, h3, h4, l, u, μ, h5, h6, h7, h8⟩ := hcon (1/((k:ℝ)+1)) (by positivity)
    have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr h6
    refine ⟨τ, b, l, (‖u‖⁻¹ : ℂ) • u, (‖u‖⁻¹ : ℂ) * μ, h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
    · rw [norm_smul]; simp [hu]
    · intro i
      have := h7 i
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ j, (N i j : ℂ) * ((‖u‖⁻¹ : ℂ) * u j) = (‖u‖⁻¹ : ℂ) * ∑ j, (N i j : ℂ) * u j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [this]; ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, h8]; ring
  choose τ b l u μ h1 h2 h3 h4 h5 h6 h7 h8 using key
  -- energy identity gives bounds on l
  let B : ℝ := ∑ i, ∑ j, |N i j|
  have hB0 : 0 ≤ B := by positivity
  have hui : ∀ k i, ‖u k i‖ ≤ 1 := fun k i => (norm_le_pi_norm (u k) i).trans (h6 k).le
  have hQ : ∀ k, ‖∑ i, (starRingEnd ℂ) (u k i) * ∑ j, (N i j : ℂ) * u k j‖ ≤ B := by
    intro k
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
    calc ‖u k i‖ * ‖∑ j, (N i j : ℂ) * u k j‖ ≤ 1 * ∑ j, |N i j| := by
          refine mul_le_mul (hui k i) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _) zero_le_one
          rw [norm_mul, Complex.norm_real]
          exact mul_le_of_le_one_right (norm_nonneg _) (hui k j)
      _ = _ := one_mul _
  have hS : ∀ k, (1:ℝ) ≤ ∑ i, ‖u k i‖^2 := by
    intro k
    obtain ⟨i, hi⟩ : ∃ i, ‖u k i‖ = ‖u k‖ := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := V)) (fun i => ‖u k i‖)
      refine ⟨i, le_antisymm (norm_le_pi_norm _ i) ?_⟩
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j; rw [← hi]; exact Finset.le_sup' (fun i => ‖u k i‖) (Finset.mem_univ j)
    calc (1:ℝ) = ‖u k i‖^2 := by rw [hi, h6]; norm_num
      _ ≤ _ := Finset.single_le_sum (f := fun i => ‖u k i‖^2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have hid : ∀ k, ∑ i, (starRingEnd ℂ) (u k i) * ∑ j, (N i j : ℂ) * u k j
      = l k * ((∑ i, ‖u k i‖^2 : ℝ) : ℂ) - ((τ k * ‖μ k‖^2 : ℝ) : ℂ) := by
    intro k
    simp_rw [h7 k]
    have e1 : ∑ i, (starRingEnd ℂ) (u k i) * (l k * u k i + μ k)
        = l k * ∑ i, (starRingEnd ℂ) (u k i) * u k i + μ k * (starRingEnd ℂ) (∑ i, u k i) := by
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, h8 k]
    have e2 : ∑ i, (starRingEnd ℂ) (u k i) * u k i = ((∑ i, ‖u k i‖^2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    rw [e2]
    have e3 : μ k * (starRingEnd ℂ) (μ k) = ((‖μ k‖^2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    push_cast at e3 ⊢
    linear_combination (-(τ k : ℂ)) * e3
  have hre : ∀ k, |(l k).re| ≤ B := by
    intro k
    have h := congrArg Complex.re (hid k)
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    have h' := (Complex.abs_re_le_norm _).trans (hQ k)
    rw [h] at h'
    have hneg : (l k).re ≤ 0 := (h5 k).trans (by linarith [h4 k])
    rw [abs_of_nonpos hneg]
    have t1 : 0 ≤ τ k * ‖μ k‖^2 := by have := h1 k; positivity
    have := (abs_le.mp h').1
    nlinarith [hS k]
  have him : ∀ k, |(l k).im| ≤ B := by
    intro k
    have h := congrArg Complex.im (hid k)
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, sub_zero] at h
    have h' := (Complex.abs_im_le_norm _).trans (hQ k)
    rw [h, abs_mul] at h'
    have : |(l k).im| * 1 ≤ |(l k).im| * |∑ i, ‖u k i‖^2| :=
      mul_le_mul_of_nonneg_left ((hS k).trans (le_abs_self _)) (abs_nonneg _)
    linarith
  have hl : ∀ k, ‖l k‖ ≤ 2*B := fun k => (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hre k, him k])
  obtain ⟨i0⟩ := ‹Nonempty V›
  have hμ : ∀ k, ‖μ k‖ ≤ 3*B := by
    intro k
    have e : μ k = ∑ j, (N i0 j : ℂ) * u k j - l k * u k i0 := by rw [h7 k i0]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖∑ j, (N i0 j : ℂ) * u k j‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j, ‖(N i0 j : ℂ) * u k j‖ ≤ ∑ j, |N i0 j| := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real]; exact mul_le_of_le_one_right (norm_nonneg _) (hui k j)
        _ ≤ B := Finset.single_le_sum (f := fun i => ∑ j, |N i j|) (fun _ _ => by positivity) (Finset.mem_univ i0)
    have a2 : ‖l k * u k i0‖ ≤ 2*B := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hui k i0)).trans (hl k)
    linarith
  -- extract a convergent subsequence
  let W : ℕ → ℂ × (V → ℂ) × ℂ := fun k => (l k, u k, μ k)
  have hW : ∀ k, W k ∈ Metric.closedBall (0:ℂ × (V → ℂ) × ℂ) (3*B+1) := by
    intro k
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    refine max_le ((hl k).trans (by linarith)) (max_le ((h6 k).le.trans (by linarith)) ((hμ k).trans (by linarith)))
  obtain ⟨⟨l0, u0, μ0⟩, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hW
  have L1 : Tendsto (fun k => l (φ k)) atTop (𝓝 l0) := (continuous_fst.tendsto _).comp hlim
  have L2 : Tendsto (fun k => u (φ k)) atTop (𝓝 u0) := ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have L3 : Tendsto (fun k => μ (φ k)) atTop (𝓝 μ0) := ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have L2i : ∀ i, Tendsto (fun k => u (φ k) i) atTop (𝓝 (u0 i)) := fun i => (tendsto_pi_nhds.mp L2) i
  have zero : Tendsto (fun k : ℕ => 1/((φ k:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have Lτ : Tendsto (fun k => τ (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (h1 _).le) (fun k => (h2 _).le) zero
  have Lb : Tendsto (fun k => b (φ k)) atTop (𝓝 (1/c)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k => norm_nonneg _) (fun k => (h3 _).le) zero
  have R1 : l0.re ≤ -1/c := by
    have := le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp L1) Lb.neg (Eventually.of_forall fun k => h5 (φ k))
    simpa [neg_div] using this
  have R2 : u0 ≠ 0 := by
    intro h0
    have := tendsto_nhds_unique ((continuous_norm.tendsto _).comp L2) (tendsto_const_nhds (x := (1:ℝ)) |>.congr fun k => (h6 (φ k)).symm)
    rw [h0] at this; simp at this
  have R3 : ∀ i, ∑ j, (N i j : ℂ) * u0 j = l0 * u0 i + μ0 := by
    intro i
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => (L2i j).const_mul _) ?_
    exact (((L1.mul (L2i i)).add L3).congr fun k => (h7 (φ k) i).symm)
  have R4 : ∑ j, u0 j = 0 := by
    have t1 := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => L2i j
    have t2 : Tendsto (fun k => -((τ (φ k) : ℝ):ℂ) * μ (φ k)) atTop (𝓝 (-((0:ℝ):ℂ) * μ0)) :=
      (((Complex.continuous_ofReal.tendsto _).comp Lτ).neg.mul L3)
    have := tendsto_nhds_unique t1 (t2.congr fun k => (h8 (φ k)).symm)
    simpa using this
  exact h l0 u0 μ0 R1 R2 R3 R4
end CTLN
