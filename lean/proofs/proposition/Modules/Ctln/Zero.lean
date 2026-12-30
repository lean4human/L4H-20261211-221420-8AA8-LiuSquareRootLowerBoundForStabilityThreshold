import Ctln.Poly
open Polynomial Finset
open scoped BigOperators
namespace CTLN
noncomputable section

/-- basis: `B (2k) = Q_k(X^2)`, `B (2k+1) = X Q_k(X^2)` with `r = 10^4` -/
def B (j : ℕ) : ℝ[X] := X^(j%2) * expand ℝ 2 (Q 10000 (j/2))

lemma B_monic (j : ℕ) : (B j).Monic ∧ (B j).natDegree = j := by
  obtain ⟨h1, h2⟩ := Q_monic 10000 (j/2)
  have h3 : (expand ℝ 2 (Q 10000 (j/2))).Monic := h1.expand (by norm_num)
  refine ⟨(monic_X_pow _).mul h3, ?_⟩
  rw [B, (monic_X_pow _).natDegree_mul h3, natDegree_X_pow, natDegree_expand, h2]; omega

lemma B_eval_even (k : ℕ) (l : ℂ) : aeval l (B (2*k)) = aeval (l^2) (Q 10000 k) := by
  have h1 : 2*k%2 = 0 := by omega
  have h2 : 2*k/2 = k := by omega
  rw [B, h1, h2, pow_zero, one_mul, expand_aeval]

lemma B_eval_odd (k : ℕ) (l : ℂ) : aeval l (B (2*k+1)) = l * aeval (l^2) (Q 10000 k) := by
  have h1 : (2*k+1)%2 = 1 := by omega
  have h2 : (2*k+1)/2 = k := by omega
  rw [B, h1, h2, pow_one, map_mul, aeval_X, expand_aeval]

lemma exists_w (y : ℂ) : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ y = w + w⁻¹ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (y^2-4) (n := 2) (by norm_num)
  let w := (y+s)/2
  have h1 : w * ((y-s)/2) = 1 := by simp only [w]; linear_combination (-1/4)*hs
  have h0 : w ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h2 : w⁻¹ = (y-s)/2 := (eq_inv_of_mul_eq_one_right h1).symm
  rcases le_or_gt 1 ‖w‖ with h | h
  · exact ⟨w, h, by rw [h2]; simp only [w]; ring⟩
  · refine ⟨w⁻¹, ?_, by rw [inv_inv, h2]; simp only [w]; ring⟩
    rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr h |>.le

theorem zero_free (M : ℕ) (hM : 1 ≤ M) (n K' a : ℝ) (hn : 225 ≤ n) (hK0 : 0 ≤ K') (hK : K' ≤ n) (ha0 : 0 ≤ a) (ha : a ≤ 2)
    (η : ℕ → ℝ) (hη : ∀ i, |η i| ≤ 1/2) (l : ℂ) (hl : l.re ≤ -100/M) :
    (n:ℂ) * aeval l (B (2*M)) + (n:ℂ) * a * aeval l (B (2*M-1))
      + ∑ i ∈ range (2*M-1), (η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i)) ≠ 0 := by
  obtain ⟨w, hw1, hw⟩ := exists_w ((l^2 + 30000)/10000)
  set R := ‖w‖ with hR
  have hR0 : 0 < R := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hR0
  have hy : l^2 + 30000 = 10000 * (w + w⁻¹) := by rw [← hw]; ring
  have hMr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hinvn : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1
  -- size of l
  have hl2 : ‖l‖^2 ≤ 50000 * R := by
    have : l^2 = 10000 * (w + w⁻¹) - 30000 := by rw [← hy]; ring
    rw [← norm_pow, this]
    calc ‖10000 * (w + w⁻¹) - 30000‖ ≤ ‖10000 * (w + w⁻¹)‖ + ‖(30000:ℂ)‖ := norm_sub_le _ _
      _ ≤ 10000 * (R + 1) + 30000 := by
          rw [norm_mul]; have : ‖w + w⁻¹‖ ≤ R + 1 := (norm_add_le _ _).trans (by linarith)
          have h1 : ‖(10000:ℂ)‖ = 10000 := by norm_num
          have h2 : ‖(30000:ℂ)‖ = 30000 := by norm_num
          rw [h1, h2]; linarith
      _ ≤ _ := by linarith
  have hl1 : ‖l‖ ≤ 225 * R := by nlinarith [sq_nonneg (‖l‖ - 200)]
  -- growth of R
  have hRM : 12/5 ≤ R^(2*M) := by
    rcases le_or_gt 2 R with h2 | h2
    · calc (12/5:ℝ) ≤ 2^2 := by norm_num
        _ ≤ 2^(2*M) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ R^(2*M) := pow_le_pow_left₀ (by norm_num) h2 _
    · have hnsq : Complex.normSq w = R^2 := by rw [hR, Complex.normSq_eq_norm_sq]
      have hre : l.re^2 - l.im^2 + 30000 = 10000 * (w.re + w.re / R^2) := by
        have := congrArg Complex.re hy
        simpa [sq, Complex.inv_re, hnsq] using this
      have him : 2 * l.re * l.im = 10000 * (w.im - w.im / R^2) := by
        have := congrArg Complex.im hy
        simp [sq, Complex.inv_im, hnsq] at this
        rw [show w.im / R^2 = w.im / (R*R) by rw [sq]]
        rw [neg_div] at this; linarith
      have hwre : |w.re| ≤ R := Complex.abs_re_le_norm w
      have hwim : |w.im| ≤ R := Complex.abs_im_le_norm w
      have hR2 : 1 ≤ R^2 := by nlinarith
      have h3 : w.re + w.re / R^2 ≤ 5/2 := by
        have a1 := le_abs_self w.re
        have a2 : w.re / R^2 ≤ 1/R := by
          rw [div_le_div_iff₀ (by positivity) hR0]; nlinarith
        have a3 : R + 1/R ≤ 5/2 := by
          rw [← sub_nonneg]; have : 5/2 - (R + 1/R) = (2-R)*(R-1/2)/R := by field_simp; ring
          rw [this]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hR0.le
        linarith
      have him2 : 5000 ≤ l.im^2 := by nlinarith [sq_nonneg l.re]
      have him3 : 70 ≤ |l.im| := by
        by_contra hc; push Not at hc
        have : |l.im|^2 < 70^2 := by apply pow_lt_pow_left₀ hc (abs_nonneg _) (by norm_num)
        rw [sq_abs] at this; linarith
      have hs : 100/M ≤ |l.re| := by
        have := neg_abs_le l.re; have h' : (-100:ℝ)/M = -(100/M) := by ring
        rw [h'] at hl; linarith
      have h4 : 14000/M ≤ |2*l.re*l.im| := by
        rw [abs_mul, abs_mul, abs_two]
        calc (14000:ℝ)/M = 2 * (100/M) * 70 := by ring
          _ ≤ _ := by gcongr
      have h5 : |2*l.re*l.im| ≤ 10000 * (R - 1/R) := by
        rw [him, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10000)]
        have : w.im - w.im/R^2 = w.im * (1 - 1/R^2) := by ring
        rw [this, abs_mul]
        have h6 : 0 ≤ 1 - 1/R^2 := by rw [sub_nonneg, div_le_one (by positivity)]; exact hR2
        rw [abs_of_nonneg h6]
        have h7 : R * (1 - 1/R^2) = R - 1/R := by field_simp
        rw [← h7]
        gcongr
      have h8 : 7/5/M ≤ R - 1/R := by
        have : (14000:ℝ)/M = 10000 * (7/5/M) := by ring
        rw [this] at h4; linarith
      have h9 : 1 + 7/5/M ≤ R^2 := by
        have e1 : R^2 - 1 = R * (R - 1/R) := by field_simp
        have e2 : 0 ≤ 7/5/(M:ℝ) := by positivity
        nlinarith
      have hm2 : (-2:ℝ) ≤ 7/5/(M:ℝ) := by
        have : 0 ≤ 7/5/(M:ℝ) := by positivity
        linarith
      calc (12/5:ℝ) = 1 + M * (7/5/M) := by field_simp; norm_num
        _ ≤ (1 + 7/5/M)^M := one_add_mul_le_pow hm2 M
        _ ≤ (R^2)^M := pow_le_pow_left₀ (by positivity) h9 _
        _ = _ := by rw [← pow_mul]
  -- values of Q
  set b := 10000 * R with hb
  have hb1 : 10000 ≤ b := by rw [hb]; linarith
  have hQ : ∀ k, aeval (l^2) (Q 10000 (k+1)) = 10000^(k+1) * (w^(k+1) + (w⁻¹)^(k+1)) := by
    intro k
    have := Q_eval (F := ℂ) 10000 w (l^2) hw0 (by simp only [Complex.coe_algebraMap]; push_cast; linear_combination hy) k
    simpa using this
  have hQu : ∀ k, ‖aeval (l^2) (Q 10000 k)‖ ≤ 2 * b^k := by
    intro k
    rcases k with _ | k
    · simp [Q]
    · rw [hQ k, norm_mul, norm_pow, hb, mul_pow]
      have h1 : ‖(10000:ℂ)‖ = 10000 := by norm_num
      rw [h1]
      have h2 : ‖w^(k+1) + (w⁻¹)^(k+1)‖ ≤ 2 * R^(k+1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, norm_pow]
        have : ‖w⁻¹‖^(k+1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hinvn
        have : 1 ≤ R^(k+1) := one_le_pow₀ hw1
        linarith
      calc (10000:ℝ)^(k+1) * ‖w^(k+1) + (w⁻¹)^(k+1)‖ ≤ 10000^(k+1) * (2 * R^(k+1)) := by gcongr
        _ = _ := by ring
  set T := b^M with hT
  have hT0 : 0 < T := by positivity
  have hQl : 7/12 * T ≤ ‖aeval (l^2) (Q 10000 M)‖ := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k+1 := ⟨M-1, by omega⟩
    rw [hQ k, norm_mul, norm_pow, hT, hb, mul_pow]
    have h1 : ‖(10000:ℂ)‖ = 10000 := by norm_num
    rw [h1]
    have hp : 0 < R^(k+1) := by positivity
    have h2 : 7/12 * R^(k+1) ≤ ‖w^(k+1) + (w⁻¹)^(k+1)‖ := by
      have h3 : ‖w^(k+1)‖ - ‖(w⁻¹)^(k+1)‖ ≤ ‖w^(k+1) + (w⁻¹)^(k+1)‖ := by
        have := norm_sub_norm_le (w^(k+1)) (-(w⁻¹)^(k+1)); simpa using this
      rw [norm_pow, norm_pow, norm_inv] at h3
      have h4 : (‖w‖⁻¹)^(k+1) ≤ 5/12 * R^(k+1) := by
        rw [inv_pow, inv_le_iff_one_le_mul₀ hp]
        have : R^(2*(k+1)) = R^(k+1) * R^(k+1) := by rw [two_mul, pow_add]
        rw [this] at hRM; nlinarith
      linarith
    calc 7/12 * ((10000:ℝ)^(k+1) * R^(k+1)) = 10000^(k+1) * (7/12 * R^(k+1)) := by ring
      _ ≤ _ := by gcongr
  -- second term
  have h2nd : ‖(a:ℂ) * aeval l (B (2*M-1))‖ ≤ 9/100 * T := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k+1 := ⟨M-1, by omega⟩
    have : 2*(k+1)-1 = 2*k+1 := by omega
    rw [this, B_eval_odd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
    calc a * (‖l‖ * ‖aeval (l^2) (Q 10000 k)‖) ≤ 2 * (225 * R * (2 * b^k)) := by gcongr; exact hQu k
      _ = 9/100 * (b * b^k) := by rw [hb]; ring
      _ = _ := by rw [hT, pow_succ]; ring
  have hBj : ∀ i ∈ range (2*M-1), ‖aeval l (B (2*M-2-i))‖ ≤ T/(1000*R) * (1/2)^(i+2) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases Nat.even_or_odd' (2*M-2-i) with ⟨k, hk | hk⟩
    · rw [hk, B_eval_even]
      obtain ⟨e, he⟩ : ∃ e, M = k+1+e := ⟨M-k-1, by omega⟩
      have hi2 : i+2 = 2 + 2*e := by omega
      refine (hQu k).trans ?_
      rw [hi2, hT, he, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h4 : (4:ℝ)^e ≤ b^e := pow_le_pow_left₀ (by norm_num) (by linarith) _
      have e1 : (1/2:ℝ)^(2+2*e) = 1/4 * (1/4)^e := by rw [pow_add, pow_mul]; norm_num
      have e2 : (1/4:ℝ)^e * 4^e = 1 := by rw [← mul_pow]; norm_num
      rw [e1]
      calc 2*b^k * (1000*R) = b^k * (2000 * R) * 1 := by ring
        _ = b^k * (2000*R) * ((1/4:ℝ)^e * 4^e) := by rw [e2]
        _ ≤ b^k * (2500*R) * ((1/4:ℝ)^e * b^e) := by gcongr; norm_num
        _ = b^(k+1+e) * (1/4 * (1/4)^e) := by rw [pow_add, pow_add, pow_one]; rw [hb]; ring
    · rw [hk, B_eval_odd, norm_mul]
      obtain ⟨e, he⟩ : ∃ e, M = k+2+e := ⟨M-k-2, by omega⟩
      have hi2 : i+2 = 3 + 2*e := by omega
      calc ‖l‖ * ‖aeval (l^2) (Q 10000 k)‖ ≤ 225 * R * (2*b^k) := by gcongr; exact hQu k
        _ ≤ _ := by
          rw [hi2, hT, he, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have h4 : (4:ℝ)^e ≤ b^e := pow_le_pow_left₀ (by norm_num) (by linarith) _
          have e1 : (1/2:ℝ)^(3+2*e) = 1/8 * (1/4)^e := by rw [pow_add, pow_mul]; norm_num
          have e2 : (1/4:ℝ)^e * 4^e = 1 := by rw [← mul_pow]; norm_num
          rw [e1]
          calc 225*R*(2*b^k) * (1000*R) = b^k * (450000 * R^2) * 1 := by ring
            _ = b^k * (450000*R^2) * ((1/4:ℝ)^e * 4^e) := by rw [e2]
            _ ≤ b^k * (12500000*R^2) * ((1/4:ℝ)^e * b^e) := by gcongr; norm_num
            _ = b^(k+2+e) * (1/8 * (1/4)^e) := by rw [pow_add, pow_add]; rw [hb]; ring
  have hKl : ‖(K':ℂ) + l‖ ≤ 2 * n * R := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hK0]; nlinarith
  have hsum : ‖∑ i ∈ range (2*M-1), (η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i))‖ ≤ n * T / 1000 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (2*M-1), ‖(η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i))‖
        ≤ ∑ i ∈ range (2*M-1), n*T/4000 * (1/2)^i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |η i| * ‖(K':ℂ) + l‖ * ‖aeval l (B (2*M-2-i))‖ ≤ 1/2 * (2*n*R) * (T/(1000*R) * (1/2)^(i+2)) := by
                gcongr; exact hη i; exact hBj i hi
            _ = _ := by rw [pow_add]; field_simp; norm_num
      _ = n*T/4000 * ∑ i ∈ range (2*M-1), (1/2:ℝ)^i := by rw [Finset.mul_sum]
      _ ≤ n*T/4000 * 2 := by
          gcongr
          rw [geom_sum_eq (by norm_num)]
          have : 0 ≤ (1/2:ℝ)^(2*M-1) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]; linarith
      _ ≤ _ := by nlinarith [mul_pos (show 0 < n by linarith) hT0]
  intro h0
  have e : (n:ℂ) * aeval l (B (2*M)) = -((n:ℂ) * ((a:ℂ) * aeval l (B (2*M-1))) + ∑ i ∈ range (2*M-1), (η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i))) := by
    linear_combination h0
  have h1 := congrArg norm e
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ n), B_eval_even] at h1
  have h2 := norm_add_le ((n:ℂ) * ((a:ℂ) * aeval l (B (2*M-1)))) (∑ i ∈ range (2*M-1), (η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i)))
  rw [← h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ n)] at h2
  have h3 := mul_le_mul_of_nonneg_left hQl (by linarith : 0 ≤ n)
  have h4 := mul_le_mul_of_nonneg_left h2nd (by linarith : 0 ≤ n)
  have h5 : 0 < n * T := mul_pos (by linarith) hT0
  linarith
end
end CTLN
