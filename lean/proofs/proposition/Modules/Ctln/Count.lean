import Ctln.Levels
open Finset
open scoped BigOperators
namespace CTLN
noncomputable section
variable {Γ : ℕ → ℝ} {M L : ℕ}

lemma AA_sqrt (h : Adm M L Γ) (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ L) : (AA Γ l : ℝ) ≤ 1100 * Real.sqrt (M * l) := by
  have hl : (0:ℝ) < l := by exact_mod_cast h1
  have hM : (0:ℝ) < M := by exact_mod_cast h.M1
  have a1 := AA_up h l h1 h2
  have a2 := h.fact l
  have a3 := Real.pow_div_factorial_le_exp (l:ℝ) hl.le l
  have hf : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [div_le_iff₀ hf] at a3
  have hp : (0:ℝ) < 2^(AA Γ l) := by positivity
  set s := Real.sqrt (M/l) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s^2 = M/l := Real.sq_sqrt (by positivity)
  have a4 : (2:ℝ)^(AA Γ l) ≤ ((370*s)^2)^l := by
    have he : Real.exp (l:ℝ) = (Real.exp 1)^l := by rw [← Real.exp_nat_mul]; simp
    have hG : (2:ℝ)^(AA Γ l) ≤ Γ l := by linarith
    have hll : (0:ℝ) < (l:ℝ)^l := by positivity
    have hG0 : 0 ≤ Γ l := by linarith
    have b1 : (2:ℝ)^(AA Γ l) * (l:ℝ)^l ≤ (50000*M)^l * (Real.exp 1)^l := by
      calc (2:ℝ)^(AA Γ l) * (l:ℝ)^l ≤ Γ l * (Real.exp l * l.factorial) := by gcongr
        _ = (l.factorial * Γ l) * Real.exp l := by ring
        _ ≤ (50000*M)^l * Real.exp l := by gcongr
        _ = _ := by rw [he]
    have b2 : (2:ℝ)^(AA Γ l) ≤ ((50000*M) * Real.exp 1 / l)^l := by
      rw [div_pow, mul_pow, le_div_iff₀ hll]; exact b1
    refine b2.trans (pow_le_pow_left₀ (by positivity) ?_ l)
    rw [mul_pow, hs2, div_le_iff₀ hl]
    have := Real.exp_one_lt_d9
    have e : (370:ℝ)^2 * (M/l) * l = 136900 * M := by field_simp; norm_num
    rw [e]; nlinarith
  have a5 := Real.log_le_log hp a4
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at a5
  have a6 : Real.log (370*s) ≤ 370*s := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have a7 := Real.log_two_gt_d9
  have a8 : (l:ℝ) * s = Real.sqrt (M*l) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have : (l:ℝ) * s * (l*s) = l*l*s^2 := by ring
    rw [this, hs2]; field_simp
  rw [← a8]
  have a9 : (0:ℝ) ≤ AA Γ l := Nat.cast_nonneg _
  push_cast at a5
  have b3 : (l:ℝ) * (2 * Real.log (370*s)) ≤ l * (2 * (370*s)) := by gcongr
  have b4 : (0:ℝ) < l * s := by positivity
  nlinarith

lemma ratio (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : Γ (l+1) ≤ 50000 * M / (l+1) * Γ l := by
  have := h.step l h2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

lemma one_le_quot (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : 1 ≤ (M:ℝ)/(l+1) := by
  rw [le_div_iff₀ (by positivity)]; have : l + 1 ≤ M := by have := h.LM; omega
  have : ((l+1 : ℕ):ℝ) ≤ M := by exact_mod_cast this
  push_cast at this; linarith

lemma dd_le (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : (dd Γ l : ℝ) ≤ 13000000 * (M/(l+1)) := by
  have hq := one_le_quot h l h2
  have hG := Gpos h (l+1) h2
  have hG' := Gpos h l h2.le
  have c1 : (dd Γ l : ℝ) < 2 * Γ (l+1) / 2^(aa Γ (l+1)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have c2 : 2 * Γ (l+1) / 2^(aa Γ (l+1)) ≤ 256 + 256 * (50000 * M/(l+1)) := by
    rw [div_le_iff₀ (by positivity)]
    have r := ratio h l h2
    have e1 := AA_low (Γ := Γ) (l+1)
    have e2 := AA_low (Γ := Γ) l
    have hq2 : 0 ≤ 50000 * (M:ℝ)/(l+1) := by positivity
    have e3 : aa Γ (l+1) = min (AA Γ (l+1)) (AA Γ l) := rfl
    have hp : (0:ℝ) < 2^(aa Γ (l+1)) := by positivity
    rcases min_choice (AA Γ (l+1)) (AA Γ l) with e | e <;> rw [e3, e]
    · have : 0 ≤ 256 * (50000 * (M:ℝ)/(l+1)) * 2^(AA Γ (l+1)) := by positivity
      linarith
    · have : 50000 * (M:ℝ)/(l+1) * Γ l ≤ 50000 * (M:ℝ)/(l+1) * (128 * 2^(AA Γ l)) := by gcongr
      have : (0:ℝ) < 2^(AA Γ l) := by positivity
      linarith
  have e : 50000 * (M:ℝ)/(l+1) = 50000 * (M/(l+1)) := by ring
  rw [e] at c2; linarith

lemma ss_le (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : (ss Γ (l+1) : ℝ) ≤ 1100 * Real.sqrt (M*(l+1)) + 100001 * (M/(l+1)) := by
  have hq := one_le_quot h l h2
  have hG' := Gpos h l h2.le
  unfold ss; push_cast
  have a1 := AA_sqrt h (l+1) (by omega) h2
  have a2 : (aa Γ (l+1) : ℝ) ≤ AA Γ (l+1) := by exact_mod_cast aa_le Γ (l+1)
  have a3 : (2:ℝ)^(AA Γ (l+1) - aa Γ (l+1)) ≤ 100001 * (M/(l+1)) := by
    have e3 : aa Γ (l+1) = min (AA Γ (l+1)) (AA Γ l) := rfl
    rcases min_choice (AA Γ (l+1)) (AA Γ l) with e | e <;> rw [e3, e]
    · simp; linarith
    · have hle : AA Γ l ≤ AA Γ (l+1) := by rw [← e]; exact min_le_left _ _
      rw [pow_sub₀ _ (by norm_num) hle, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have r := ratio h l h2
      have e1 := AA_up h (l+1) (by omega) h2
      have e2 := AA_low (Γ := Γ) l
      have : 50000 * (M:ℝ)/(l+1) * Γ l ≤ 50000 * (M:ℝ)/(l+1) * (128 * 2^(AA Γ l)) := by gcongr
      have hp : (0:ℝ) < (M/(l+1)) * 2^(AA Γ l) := by positivity
      have e5 : 50000 * (M:ℝ)/(l+1) * (128 * 2^(AA Γ l)) = 6400000 * ((M/(l+1)) * 2^(AA Γ l)) := by ring
      rw [e5] at this
      linarith
  push_cast at a1; linarith

lemma tt_bd (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : (tt Γ l : ℝ) ≤ 1100 * Real.sqrt (M*(l+1)) + 200002 * (M/(l+1)) := by
  have hq := one_le_quot h l h2
  have h0 : (tt Γ l : ℝ) ≤ ss Γ l := by exact_mod_cast tt_le Γ l
  refine h0.trans ?_
  rcases l with _ | l
  · have : ss Γ 0 = 1 := by simp [ss, aa, AA0 h]
    rw [this]; have h9 := Real.sqrt_nonneg ((M:ℝ)*(((0:ℕ):ℝ)+1))
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, div_one, mul_one] at *; linarith
  · have := ss_le h l (by omega)
    have e1 : Real.sqrt (M*((l:ℝ)+1)) ≤ Real.sqrt (M*(((l+1:ℕ):ℝ)+1)) := by
      apply Real.sqrt_le_sqrt; push_cast; gcongr; linarith
    have e2 : (M:ℝ)/(l+1) ≤ 2 * (M/(((l+1:ℕ):ℝ)+1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
      have : (0:ℝ) ≤ M := by positivity
      have : (0:ℝ) ≤ l := by positivity
      nlinarith
    linarith

/-- number of nodes and arcs at level `l+1` -/
def sz (Γ : ℕ → ℝ) (l : ℕ) : ℝ := 2 * ss Γ (l+1) + dd Γ l * tt Γ l + dd Γ l

lemma sz_nonneg (l : ℕ) : 0 ≤ sz Γ l := by unfold sz; positivity

lemma small_sz (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : (2 * ss Γ (l+1) + dd Γ l : ℝ) ≤ 20000000 * M := by
  have a := ss_le h l h2; have b := dd_le h l h2
  have hM : (0:ℝ) ≤ M := by positivity
  have hl : ((l+1 : ℕ):ℝ) ≤ M := by exact_mod_cast (show l+1 ≤ M by have := h.LM; omega)
  push_cast at hl
  have e1 : Real.sqrt (M*((l:ℝ)+1)) ≤ M := by
    rw [Real.sqrt_le_left hM]; nlinarith
  have e2 : (M:ℝ)/(l+1) ≤ M := div_le_self hM (by linarith [show (0:ℝ) ≤ l by positivity])
  linarith

lemma sz_sum (h : Adm M L Γ) : ∑ l ∈ range L, sz Γ l ≤ 10^13 * (M:ℝ)^2 := by
  have hM : (0:ℝ) < M := by exact_mod_cast h.M1
  have key : ∀ l ∈ range L, sz Γ l ≤ 13000010 * (1101 * (M * Real.sqrt M) * (1/Real.sqrt ((l:ℝ)+1)) + 200003 * M^2 * (1/((l:ℝ)+1)^2)) := by
    intro l hl
    rw [mem_range] at hl
    have hq := one_le_quot h l hl
    have a := ss_le h l hl; have b := dd_le h l hl; have c := tt_bd h l hl
    have hl1 : (0:ℝ) < (l:ℝ)+1 := by positivity
    set u := (M:ℝ)/(l+1) with hu
    set s := Real.sqrt (M*((l:ℝ)+1)) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have e1 : u * s = (M * Real.sqrt M) * (1/Real.sqrt ((l:ℝ)+1)) := by
      rw [hs, Real.sqrt_mul hM.le, hu]
      have h3 : 0 < Real.sqrt ((l:ℝ)+1) := Real.sqrt_pos.mpr hl1
      have h4 : Real.sqrt ((l:ℝ)+1) ^2 = l+1 := Real.sq_sqrt hl1.le
      field_simp; rw [h4]
    have e2 : u * u = M^2 * (1/((l:ℝ)+1)^2) := by rw [hu]; field_simp
    have f1 : (dd Γ l : ℝ) * (tt Γ l + 1) ≤ 13000000 * u * (1100*s+200002*u+1) := by gcongr
    have f2 : s ≤ u * s := le_mul_of_one_le_left hs0 hq
    have f3 : u ≤ u*u := le_mul_of_one_le_left (by linarith) hq
    unfold sz
    calc (2 * ss Γ (l+1) + dd Γ l * tt Γ l + dd Γ l : ℝ) = 2 * ss Γ (l+1) + dd Γ l * (tt Γ l + 1) := by ring
      _ ≤ 13000010 * (1101 * (u*s) + 200003 * (u*u)) := by nlinarith [mul_nonneg (show 0 ≤ u by linarith) hs0]
      _ = _ := by rw [e1, e2]; ring
  refine (sum_le_sum key).trans ?_
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  have s1 : ∀ n : ℕ, ∑ l ∈ range n, 1/Real.sqrt ((l:ℝ)+1) ≤ 2 * Real.sqrt n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h3 : 0 < Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
      have h4 : Real.sqrt ((n:ℝ)+1)^2 = n+1 := Real.sq_sqrt (by positivity)
      have h5 : Real.sqrt (n:ℝ)^2 = n := Real.sq_sqrt (by positivity)
      have h6 : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
      have h7 : 1/Real.sqrt ((n:ℝ)+1) ≤ 2 * (Real.sqrt ((n:ℝ)+1) - Real.sqrt n) := by
        rw [div_le_iff₀ h3]; nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1) - Real.sqrt n)]
      push_cast; linarith
  have s2 : ∀ n : ℕ, ∑ l ∈ range n, 1/((l:ℝ)+1)^2 ≤ 2 - 2/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have e : 2/((n:ℝ)+1) - 2/((n:ℝ)+2) = 2/(((n:ℝ)+1)*((n:ℝ)+2)) := by field_simp; ring
      have e2 : 1/((n:ℝ)+1)^2 ≤ 2/(((n:ℝ)+1)*((n:ℝ)+2)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0:ℝ) ≤ n := by positivity
        nlinarith
      push_cast
      have e3 : (n:ℝ)+1+1 = n+2 := by ring
      rw [e3]; linarith
  have t1 := s1 L
  have t2 : ∑ l ∈ range L, 1/((l:ℝ)+1)^2 ≤ 2 := (s2 L).trans (sub_le_self _ (by positivity))
  have t3 : Real.sqrt L ≤ Real.sqrt M := Real.sqrt_le_sqrt (by exact_mod_cast h.LM)
  have t4 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt hM.le
  have t5 : 1101 * (M * Real.sqrt M) * ∑ l ∈ range L, 1/Real.sqrt ((l:ℝ)+1) ≤ 1101 * (M * Real.sqrt M) * (2 * Real.sqrt M) := by
    gcongr; linarith
  have t6 : 200003 * (M:ℝ)^2 * ∑ l ∈ range L, 1/((l:ℝ)+1)^2 ≤ 200003 * M^2 * 2 := by gcongr
  have t7 : 1101 * (M * Real.sqrt M) * (2 * Real.sqrt M) = 2202 * (M:ℝ)^2 := by linear_combination (2202 * M) * t4
  rw [t7] at t5
  have : (0:ℝ) ≤ (M:ℝ)^2 := by positivity
  linarith

lemma dd_pow (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : (dd Γ l : ℝ) * 2^(aa Γ (l+1)) ≤ 3 * Γ (l+1) ∧ 2 * Γ (l+1) ≤ (dd Γ l : ℝ) * 2^(aa Γ (l+1)) := by
  have hG := h.big (l+1) (by omega) h2
  have hp : (0:ℝ) < 2^(aa Γ (l+1)) := by positivity
  have c1 : (dd Γ l : ℝ) < 2 * Γ (l+1) / 2^(aa Γ (l+1)) + 1 := Nat.ceil_lt_add_one (by positivity)
  have c2 : 2 * Γ (l+1) / 2^(aa Γ (l+1)) ≤ (dd Γ l : ℝ) := Nat.le_ceil _
  have c3 : (2:ℝ)^(aa Γ (l+1)) ≤ 2^(AA Γ (l+1)) := pow_le_pow_right₀ (by norm_num) (aa_le Γ _)
  have c4 := AA_up h (l+1) (by omega) h2
  constructor
  · have : (dd Γ l : ℝ) * 2^(aa Γ (l+1)) ≤ (2 * Γ (l+1) / 2^(aa Γ (l+1)) + 1) * 2^(aa Γ (l+1)) := by gcongr
    rw [add_mul, div_mul_cancel₀ _ hp.ne'] at this; linarith
  · rwa [div_le_iff₀ hp] at c2

/-- walks from level `p+1` to all nodes at level `p+1+k` -/
def tot (Γ : ℕ → ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 2 * ss Γ (p+1) + dd Γ p
  | (k+1) => 2 * (∑ i ∈ range (ss Γ (p+1+(k+1))), walk Γ (p+1) (k+1) i : ℕ)
      + dd Γ (p+1+k) * (∑ i ∈ range (tt Γ (p+1+k)), walk Γ (p+1) k i : ℕ)

lemma tot_nonneg (p k : ℕ) : 0 ≤ tot Γ p k := by cases k <;> simp only [tot] <;> positivity

lemma tot_le (h : Adm M L Γ) (p k : ℕ) (h2 : p + 1 + k ≤ L) : tot Γ p k ≤ sz Γ (p+k) + 776 * (Γ (p+1+k) / Γ p) := by
  have hGp := Gpos h p (by omega)
  have hG := Gpos h (p+1+k) h2
  rcases k with _ | k
  · simp only [tot, sz, add_zero] at *
    have : 0 ≤ 776 * (Γ (p+1) / Γ p) := by positivity
    have : (0:ℝ) ≤ dd Γ p * tt Γ p := by positivity
    linarith
  · simp only [tot]
    have w1 := walk_sum h p (k+1) (ss Γ (p+1+(k+1))) h2 (2 * 2^(AA Γ (p+1+(k+1)))) (by exact_mod_cast sum_ss Γ _)
    have w2 := walk_sum h p k (tt Γ (p+1+k)) (by omega) (2 * 2^(aa Γ (p+1+k+1))) (by exact_mod_cast (sum_tt Γ _).2)
    have u1 := AA_up h (p+1+(k+1)) (by omega) h2
    have u2 := (dd_pow h (p+1+k) (by omega)).1
    have e : p + (k+1) = p+1+k := by ring
    have e' : p+1+(k+1) = p+1+k+1 := by ring
    rw [e, sz]; rw [e'] at w1 u1 hG ⊢
    have hd : (0:ℝ) ≤ dd Γ (p+1+k) := by positivity
    have w3 := mul_le_mul_of_nonneg_left w2 hd
    have v1 : 128 * (2 * 2^(AA Γ (p+1+k+1))) / Γ p ≤ 4 * (Γ (p+1+k+1) / Γ p) := by
      rw [← mul_div_assoc]; gcongr ?_ / _; linarith
    have v2 : (dd Γ (p+1+k) : ℝ) * (tt Γ (p+1+k) + 128 * (2 * 2^(aa Γ (p+1+k+1))) / Γ p) ≤ dd Γ (p+1+k) * tt Γ (p+1+k) + 768 * (Γ (p+1+k+1) / Γ p) := by
      have : (dd Γ (p+1+k) : ℝ) * (tt Γ (p+1+k) + 128 * (2 * 2^(aa Γ (p+1+k+1))) / Γ p) = dd Γ (p+1+k) * tt Γ (p+1+k) + 256 * (dd Γ (p+1+k) * 2^(aa Γ (p+1+k+1))) / Γ p := by ring
      rw [this]
      have : 256 * ((dd Γ (p+1+k) : ℝ) * 2^(aa Γ (p+1+k+1))) / Γ p ≤ 768 * (Γ (p+1+k+1) / Γ p) := by
        rw [← mul_div_assoc]; gcongr ?_ / _; linarith
      linarith
    linarith

lemma sz_le (h : Adm M L Γ) (l : ℕ) (h2 : l < L) : sz Γ l ≤ 10^13 * (M:ℝ)^2 :=
  (single_le_sum (fun i _ => sz_nonneg i) (mem_range.mpr h2)).trans (sz_sum h)

lemma gam_quot (h : Adm M L Γ) (p k : ℕ) (h2 : p + 1 + k ≤ L) : Γ (p+1+k) / Γ p ≤ Γ (k+1) := by
  have hGp := Gpos h p (by omega)
  have h3 := h.ch p (k+1)
  have hG := Gpos h (p+1+k) h2
  rw [show p+(k+1) = p+1+k by ring] at h3
  have h4 : (1:ℝ) ≤ (p+1+k).choose p := by exact_mod_cast Nat.choose_pos (by omega)
  rw [div_le_iff₀ (by linarith)]; nlinarith

lemma tot_le' (h : Adm M L Γ) (p k : ℕ) (h2 : p + 1 + k ≤ L) : tot Γ p k ≤ 10^13 * (M:ℝ)^2 + 776 * Γ (k+1) := by
  have := tot_le h p k h2; have := sz_le h (p+k) (by omega); have := gam_quot h p k h2
  linarith

/-- all walks with `k+1` steps -/
lemma TT_le (h : Adm M L Γ) (k : ℕ) (hk : k + 1 < L) :
    ∑ p ∈ range (L - (k+1)), tot Γ p (k+1) ≤ 10^13 * (M:ℝ)^2 + 1552 * Γ (k+2) := by
  have hG := Gpos h (k+2) hk
  have key : ∀ p ∈ range (L-(k+1)), tot Γ p (k+1) ≤ sz Γ (p+(k+1)) + 776 * Γ (k+2) * (2 * (1/((p:ℝ)+1) - 1/((p:ℝ)+2))) := by
    intro p hp
    rw [mem_range] at hp
    refine (tot_le h p (k+1) (by omega)).trans ?_
    have hGp := Gpos h p (by omega)
    have h3 := h.ch p (k+2)
    rw [show p+(k+2) = p+1+(k+1) by ring] at h3
    have hG2 := Gpos h (p+1+(k+1)) (by omega)
    have h4 : ((p:ℝ)+1)*(p+2)/2 ≤ (p+1+(k+1)).choose p := by
      have c1 : (p+2).choose p ≤ (p+1+(k+1)).choose p := Nat.choose_le_choose p (by omega)
      have c2 : (p+2).choose p = (p+2)*(p+1)/2 := by rw [Nat.choose_symm_add, Nat.choose_two_right]; rfl
      have c3 : 2 * ((p+2)*(p+1)/2) = (p+2)*(p+1) := Nat.mul_div_cancel' (by have := Nat.even_mul_succ_self (p+1); rw [mul_comm]; exact this.two_dvd)
      have c4 : (2:ℝ) * ((p+2).choose p : ℕ) = (p+2)*(p+1) := by rw [c2]; exact_mod_cast c3
      have c5 : (((p+2).choose p : ℕ):ℝ) ≤ ((p+1+(k+1)).choose p : ℕ) := by exact_mod_cast c1
      linarith
    have e : 1/((p:ℝ)+1) - 1/((p:ℝ)+2) = 1/(((p:ℝ)+1)*(p+2)) := by field_simp; ring
    have : Γ (p+1+(k+1)) / Γ p ≤ Γ (k+2) * (2 * (1/((p:ℝ)+1) - 1/((p:ℝ)+2))) := by
      rw [e, div_le_iff₀ (by linarith)]
      have h5 : ((p:ℝ)+1)*(p+2)/2 * Γ (p+1+(k+1)) ≤ Γ p * Γ (k+2) := le_trans (by gcongr) h3
      have h6 : Γ (k+2) * (2 * (1/(((p:ℝ)+1)*(p+2)))) * Γ p = (Γ p * Γ (k+2)) / (((p:ℝ)+1)*(p+2)/2) := by field_simp
      rw [h6, le_div_iff₀ (by positivity)]; linarith
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have t : ∀ n : ℕ, ∑ p ∈ range n, (1/((p:ℝ)+1) - 1/((p:ℝ)+2)) ≤ 1 := by
    intro n
    have : ∑ p ∈ range n, (1/((p:ℝ)+1) - 1/((p:ℝ)+2)) = 1 - 1/((n:ℝ)+1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [this]; have : 0 ≤ 1/((n:ℝ)+1) := by positivity
    linarith
  have t2 : ∑ p ∈ range (L-(k+1)), sz Γ (p+(k+1)) ≤ ∑ l ∈ range L, sz Γ l := by
    have e : L = (k+1) + (L-(k+1)) := by omega
    conv_rhs => rw [e, sum_range_add]
    have : 0 ≤ ∑ x ∈ range (k+1), sz Γ x := sum_nonneg fun _ _ => sz_nonneg _
    have e2 : ∑ x ∈ range (L-(k+1)), sz Γ (k+1+x) = ∑ p ∈ range (L-(k+1)), sz Γ (p+(k+1)) := sum_congr rfl fun x _ => by rw [add_comm]
    linarith
  have t3 := sz_sum h
  have t4 := t (L-(k+1))
  have : 776 * Γ (k+2) * (2 * ∑ p ∈ range (L-(k+1)), (1/((p:ℝ)+1) - 1/((p:ℝ)+2))) ≤ 776 * Γ (k+2) * (2 * 1) := by gcongr
  linarith
end
end CTLN
