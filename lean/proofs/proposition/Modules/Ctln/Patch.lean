import Ctln.Seqs
import Ctln.Zero
open Polynomial Finset
open scoped BigOperators
namespace CTLN
noncomputable section

def bb (j p : ℕ) : ℝ := (Q 10000 (j/2)).coeff (j/2 - p)

lemma Bz (l : ℂ) (hl : l ≠ 0) (j : ℕ) : aeval l (B j) = l^j * ∑ p ∈ range (j/2+1), (bb j p : ℂ) * (l⁻¹)^(2*p) := by
  have h1 : aeval l (B j) = l^(j%2) * aeval (l^2) (Q 10000 (j/2)) := by
    rw [B, map_mul, map_pow, aeval_X, expand_aeval]
  rw [h1, aeval_eq_sum_range' (n := j/2+1) (by rw [(Q_monic 10000 (j/2)).2]; omega), ← sum_range_reflect, mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  have e : j/2+1-1-p = j/2-p := by omega
  rw [e, bb, inv_pow]
  have h2 : l^j = l^(j%2) * (l^2)^(j/2-p) * l^(2*p) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  rw [h2]
  have : l^(2*p) ≠ 0 := pow_ne_zero _ hl
  rw [Algebra.smul_def]; simp only [Complex.coe_algebraMap]; field_simp

def gm (N i j : ℕ) : ℝ := if i ≤ j ∧ (j - i) % 2 = 0 then bb (N - 1 - i) ((j-i)/2) else 0

lemma gm_sum (N i : ℕ) (hi : i < N) (z : ℂ) :
    z^(i+1) * ∑ p ∈ range ((N-1-i)/2+1), (bb (N-1-i) p : ℂ) * z^(2*p) = ∑ j ∈ range N, (gm N i j : ℂ) * z^(j+1) := by
  have : ∀ j, (gm N i j : ℂ) * z^(j+1) = if i ≤ j ∧ (j - i) % 2 = 0 then (bb (N - 1 - i) ((j-i)/2) : ℂ) * z^(j+1) else 0 := by
    intro j; unfold gm; split_ifs <;> simp
  simp only [this]; rw [← sum_filter, mul_sum]
  refine sum_nbij' (fun p => i + 2*p) (fun j => (j-i)/2) ?_ ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_range] at hp; rw [mem_filter, mem_range]; omega
  · intro j hj; rw [mem_filter, mem_range] at hj; rw [mem_range]; omega
  · intro p _; omega
  · intro j hj; rw [mem_filter] at hj; omega
  · intro p _
    rw [show (i+2*p-i)/2 = p by omega, show i + 2*p + 1 = (i+1) + 2*p by ring, pow_add]; ring

lemma split_par (F : ℕ → ℂ) (k : ℕ) : ∑ i ∈ range (2*k+1), F i = ∑ p ∈ range (k+1), F (2*p) + ∑ p ∈ range k, F (2*p+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ (fun p => F (2*p)) (k+1), sum_range_succ (fun p => F (2*p+1)) k]
    rw [show 2*k+1+1 = 2*(k+1) by ring]; ring

lemma round_all (N : ℕ) (x : ℕ → ℝ) (γ : ℕ → ℕ → ℝ) (hγ : ∀ i, i < N → γ i i = 1) :
    ∃ η : ℕ → ℝ, (∀ i, |η i| ≤ 1/2) ∧ ∀ i, i < N → ∃ f : ℤ, (f:ℝ) = x i + ∑ i' ∈ range (i+1), η i' * γ i' i := by
  induction N with
  | zero => exact ⟨0, fun i => by simp, fun i h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨η, h1, h2⟩ := ih fun i hi => hγ i (by omega)
    set t := x N + ∑ i' ∈ range N, η i' * γ i' N
    refine ⟨Function.update η N (round t - t), ?_, ?_⟩
    · intro i
      by_cases h : i = N
      · subst h; rw [Function.update_self, abs_sub_comm]; exact abs_sub_round t
      · rw [Function.update_of_ne h]; exact h1 i
    · intro i hi
      have e : ∀ n, n ≤ N → ∑ i' ∈ range n, Function.update η N (round t - t) i' * γ i' i = ∑ i' ∈ range n, η i' * γ i' i := by
        intro n hn; refine sum_congr rfl fun i' hi' => ?_
        rw [mem_range] at hi'; rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_or_ge i N with h | h
      · obtain ⟨f, hf⟩ := h2 i h
        exact ⟨f, by rw [e _ (by omega)]; exact hf⟩
      · have : i = N := by omega
        subst this
        refine ⟨round t, ?_⟩
        rw [sum_range_succ, e _ le_rfl, Function.update_self, hγ i (by omega)]; ring

/-- combined coefficient sequence -/
def Xs (G O : ℕ → ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then G (i/2+1) else O (i/2+1)

variable {M : ℕ} {G O : ℕ → ℝ}

lemma Xs_even (p : ℕ) : Xs G O (2*p) = G (p+1) := by
  unfold Xs; rw [if_pos (by omega)]; congr 1; omega
lemma Xs_odd (p : ℕ) : Xs G O (2*p+1) = O (p+1) := by
  unfold Xs; rw [if_neg (by omega)]; congr 1; omega

lemma Xs_big (h : Seqs M G O) (i : ℕ) (hi : i + 1 < 2*M) : 64 ≤ Xs G O i := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · rw [Xs_even]; exact h.G_a.big _ (by omega) (by omega)
  · rw [Xs_odd]; exact h.O_a.big _ (by omega) (by omega)

lemma Xs_step (h : Seqs M G O) (i : ℕ) (hi : i + 2 < 2*M) : Xs G O (i+1) ≤ 100000 * M * Xs G O i := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast h.G_a.M1
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · rw [Xs_even, Xs_odd]
    have := h.X2 (p+1) (by omega); have h3 := h.O_nn (p+1)
    nlinarith
  · rw [show 2*p+1+1 = 2*(p+1) by ring, Xs_even, Xs_odd]
    have h1 := h.X3 (p+1) (by omega)
    have h3 := h.O_nn (p+1)
    have h2 : O (p+1+1) ≤ 50000 * M * O (p+1) := by
      rcases Nat.lt_or_ge (p+1) (M-1) with h4 | h4
      · have := h.O_a.step (p+1) h4
        have h5 := h.O_nn (p+1+1)
        have h6 : (0:ℝ) ≤ ((p+1:ℕ):ℝ) := by positivity
        nlinarith
      · have h7 : p + 1 = M - 1 := by omega
        have h8 := h.O_a.ch 1 (p+1)
        have h9 := h.O_a.step 0 (by omega)
        rw [h.O_a.h0] at h9
        have h10 : ((1+(p+1)).choose 1 : ℝ) = p+1+1 := by rw [Nat.choose_one_right]; push_cast; ring
        rw [h10, show 1+(p+1) = p+1+1 by ring] at h8
        have h5 := h.O_nn (p+1+1)
        have h6 : (0:ℝ) ≤ (p:ℝ) := by positivity
        have h11 : O 1 ≤ 50000 * M := by simpa using h9
        have h12 := mul_le_mul_of_nonneg_right h11 h3
        nlinarith
    nlinarith

lemma gm_bound (h : Seqs M G O) (hM : 3 ≤ M) (i' i : ℕ) (h1 : i' ≤ i) (hi : i + 1 < 2*M) :
    0 ≤ gm (2*M-1) i' i ∧ gm (2*M-1) i' i ≤ Xs G O i / 10000 * (1/2)^i' := by
  have hX := Xs_big h i hi
  unfold gm
  split_ifs with h2
  · have key : ∀ T n t j' : ℕ, n + (j'+1) = T → Xs G O i = (Q 10000 T).coeff t → i' ≤ 2*j'+1 →
        0 ≤ (Q 10000 n).coeff t ∧ (Q 10000 n).coeff t ≤ Xs G O i / 10000 * (1/2)^i' := by
      intro T n t j' e1 e2 e3
      refine ⟨(Q_grow 10000 (by norm_num) n t).1, ?_⟩
      have h3 := Q_pow 10000 (by norm_num) n t (j'+1)
      rw [e1, ← e2] at h3
      have h4 : (2:ℝ)^i' ≤ (2*10000)^j' * 2 := by
        calc (2:ℝ)^i' ≤ 2^(2*j'+1) := pow_le_pow_right₀ (by norm_num) e3
          _ = 4^j' * 2 := by rw [pow_succ, pow_mul]; norm_num
          _ ≤ _ := by gcongr; norm_num
      have hc := (Q_grow 10000 (by norm_num) n t).1
      have e : (1/2:ℝ)^i' * 2^i' = 1 := by rw [← mul_pow]; norm_num
      have h5 : (Q 10000 n).coeff t * 2^i' ≤ Xs G O i / 10000 := by
        have : (Q 10000 n).coeff t * 2^i' ≤ (Q 10000 n).coeff t * ((2*10000)^j' * 2) := by gcongr
        have e4 : ((2:ℝ)*10000)^(j'+1) * (Q 10000 n).coeff t = 10000 * ((Q 10000 n).coeff t * ((2*10000)^j' * 2)) := by rw [pow_succ]; ring
        rw [e4] at h3; rw [le_div_iff₀ (by norm_num)]; linarith
      calc (Q 10000 n).coeff t = ((Q 10000 n).coeff t * 2^i') * (1/2)^i' := by rw [mul_assoc, mul_comm (2^i'), e, mul_one]
        _ ≤ _ := by gcongr
    unfold bb
    rcases Nat.even_or_odd' i' with ⟨j', rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2*j := ⟨i/2, by omega⟩
      have e1 : (2*M-1-1-2*j')/2 = M-1-j' := by omega
      have e2 : M-1-j' - (2*j-2*j')/2 = M-1-j := by omega
      rw [e1, e2]
      refine key M _ _ j' (by omega) ?_ (by omega)
      rw [Xs_even, h.G_c _ (by omega)]; congr 1; omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = 2*j+1 := ⟨i/2, by omega⟩
      have e1 : (2*M-1-1-(2*j'+1))/2 = M-2-j' := by omega
      have e2 : M-2-j' - (2*j+1-(2*j'+1))/2 = M-2-j := by omega
      rw [e1, e2]
      refine key (M-1) _ _ j' (by omega) ?_ (by omega)
      rw [Xs_odd, h.O_c _ (by omega)]; congr 1; omega
  · refine ⟨le_rfl, by positivity⟩

lemma gm_diag (i : ℕ) (hi : i < 2*M-1) : gm (2*M-1) i i = 1 := by
  unfold gm bb
  rw [if_pos (by simp)]; simp
  have := Q_monic 10000 ((2*M-1-1-i)/2)
  have h2 := this.1.coeff_natDegree
  rwa [this.2] at h2

lemma eta_sum (h : Seqs M G O) (hM : 3 ≤ M) (η : ℕ → ℝ) (hη : ∀ i, |η i| ≤ 1/2) (i : ℕ) (hi : i + 1 < 2*M) :
    |∑ i' ∈ range (i+1), η i' * gm (2*M-1) i' i| ≤ Xs G O i / 10000 := by
  have hX := Xs_big h i hi
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i' ∈ range (i+1), |η i' * gm (2*M-1) i' i| ≤ ∑ i' ∈ range (i+1), Xs G O i / 20000 * (1/2)^i' := by
        refine sum_le_sum fun i' hi' => ?_
        rw [mem_range] at hi'
        have := gm_bound h hM i' i (by omega) hi
        rw [abs_mul, abs_of_nonneg this.1]
        calc |η i'| * gm (2*M-1) i' i ≤ 1/2 * (Xs G O i / 10000 * (1/2)^i') := mul_le_mul (hη i') this.2 this.1 (by norm_num)
          _ = _ := by ring
    _ = Xs G O i / 20000 * ∑ i' ∈ range (i+1), (1/2:ℝ)^i' := by rw [mul_sum]
    _ ≤ Xs G O i / 20000 * 2 := by
        gcongr
        rw [geom_sum_eq (by norm_num)]
        have : 0 ≤ (1/2:ℝ)^(i+1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]; linarith
    _ = _ := by ring

/-- hypotheses on the digit-independent data -/
structure WB (M : ℕ) (G O : ℕ → ℝ) (n K' : ℝ) (w : ℕ → ℝ) : Prop where
  K1 : 10^9 * (M:ℝ) ≤ K'
  n1 : K' ≤ n
  n2 : n ≤ 1.01 * K'
  w0 : |w 0 - K'| ≤ 0.01 * K'
  w1 : ∀ i, i < 2*M-1 → |w (i+1)| ≤ 0.01 * K' * Xs G O i

/-- backward solution -/
def xr (n K' : ℝ) (τ w : ℕ → ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | (k+1) => (n * τ (N-1-k) - w (N-k) - xr n K' τ w N k) / K'

def ta (G O : ℕ → ℝ) (a : ℝ) (i : ℕ) : ℝ := (if i % 2 = 0 then 1 else a) * Xs G O i

variable {n K' : ℝ} {w : ℕ → ℝ}

lemma xr_step (n K' a X v p u : ℝ) (hK : 0 < K') (h1 : K' ≤ n) (h2 : n ≤ 1.01*K') (h3 : 0.9 ≤ a) (h4 : a ≤ 1.1) (hX : 0 ≤ X)
    (hv : |v| ≤ 0.01 * K' * X) (hp : |p| ≤ 0.01 * K' * X) (r : ℝ) (hr : r = (n * X - v - p) / K' ∨ r = (n * (a * X) - v - p) / K') :
    |r - X| ≤ 0.15 * X := by
  rw [abs_le] at hv hp
  have hKX : 0 ≤ K' * X := by positivity
  have n1 : K' * X ≤ n * X := by gcongr
  have n2 : n * X ≤ 1.01 * (K' * X) := by rw [← mul_assoc]; gcongr
  have hn : 0 ≤ n * X := by linarith
  have a1 : 0.9 * (n * X) ≤ a * (n * X) := by gcongr
  have a2 : a * (n * X) ≤ 1.1 * (n * X) := by gcongr
  rcases hr with rfl | rfl
  · rw [div_sub' hK.ne', abs_div, abs_of_pos hK, div_le_iff₀ hK, abs_le]; constructor <;> linarith
  · rw [div_sub' hK.ne', abs_div, abs_of_pos hK, div_le_iff₀ hK, abs_le]; constructor <;> linarith

lemma xr_bound (h : Seqs M G O) (hw : WB M G O n K' w) (a : ℝ) (ha : 0.9 ≤ a) (ha2 : a ≤ 1.1) (k : ℕ) (hk : k < 2*M-1) :
    |xr n K' (ta G O a) w (2*M-1) (k+1) - Xs G O (2*M-1-1-k)| ≤ 0.15 * Xs G O (2*M-1-1-k) := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast h.G_a.M1
  have hK := hw.K1
  have hK0 : 0 < K' := by nlinarith
  induction k with
  | zero =>
    have hX := Xs_big h (2*M-1-1-0) (by omega)
    have hp0 : |(0:ℝ)| ≤ 0.01 * K' * Xs G O (2*M-1-1-0) := by rw [abs_zero]; positivity
    refine xr_step n K' a (Xs G O (2*M-1-1-0)) (w ((2*M-1-1-0)+1)) 0 0 hK0 hw.n1 hw.n2 ha ha2 (by linarith) (hw.w1 _ (by omega)) hp0 _ ?_
    · by_cases h2 : (2*M-1-1-0) % 2 = 0
      · left; simp only [xr, ta, if_pos h2]; rw [show 2*M-1-1-0+1 = 2*M-1-0 by omega]; try ring
      · right; simp only [xr, ta, if_neg h2]; rw [show 2*M-1-1-0+1 = 2*M-1-0 by omega]; try ring
  | succ k ih =>
    have hX := Xs_big h (2*M-1-1-(k+1)) (by omega)
    have h3 := ih (by omega)
    have hX2 := Xs_big h (2*M-1-1-k) (by omega)
    have h4 := Xs_step h (2*M-1-1-(k+1)) (by omega)
    rw [show 2*M-1-1-(k+1)+1 = 2*M-1-1-k by omega] at h4
    refine xr_step n K' a (Xs G O (2*M-1-1-(k+1))) (w ((2*M-1-1-(k+1))+1)) (xr n K' (ta G O a) w (2*M-1) (k+1)) 0 hK0 hw.n1 hw.n2 ha ha2 (by linarith) (hw.w1 _ (by omega)) ?_ _ ?_
    · have h5 : |xr n K' (ta G O a) w (2*M-1) (k+1)| ≤ 1.15 * Xs G O (2*M-1-1-k) := by
        rw [abs_le] at h3 ⊢; constructor <;> linarith
      refine h5.trans ?_
      have h6 : 10^9 * (M:ℝ) * Xs G O (2*M-1-1-(k+1)) ≤ K' * Xs G O (2*M-1-1-(k+1)) := by gcongr
      nlinarith
    · by_cases h2 : (2*M-1-1-(k+1)) % 2 = 0
      · left; rw [xr]; simp only [ta, if_pos h2]; rw [show 2*M-1-1-(k+1)+1 = 2*M-1-(k+1) by omega]; try ring
      · right; rw [xr]; simp only [ta, if_neg h2]; rw [show 2*M-1-1-(k+1)+1 = 2*M-1-(k+1) by omega]; try ring

lemma xr_cont (N k : ℕ) : Continuous fun a : ℝ => xr n K' (ta G O a) w N k := by
  induction k with
  | zero => simp only [xr]; exact continuous_const
  | succ k ih =>
    simp only [xr]
    refine Continuous.div_const ?_ _
    refine ((continuous_const.mul ?_).sub continuous_const).sub ih
    unfold ta
    by_cases h : (N-1-k) % 2 = 0
    · simp only [if_pos h]; exact continuous_const
    · simp only [if_neg h]; exact continuous_id.mul continuous_const

lemma exists_a (h : Seqs M G O) (hw : WB M G O n K' w) : ∃ a, 0.9 ≤ a ∧ a ≤ 1.1 ∧ xr n K' (ta G O a) w (2*M-1) (2*M-1) = n * a - w 0 := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast h.G_a.M1
  have hM' := h.G_a.M1
  have hK := hw.K1
  have hK0 : 0 < K' := by nlinarith
  have hG : Xs G O 0 ≤ 50000 * M := by
    have := h.G_a.step 0 (by omega); rw [h.G_a.h0] at this
    have e := Xs_even (G := G) (O := O) 0
    simp only [mul_zero, zero_add] at e; rw [e]; simpa using this
  have hX := Xs_big h 0 (by omega)
  have hb : ∀ a : ℝ, 0.9 ≤ a → a ≤ 1.1 → |xr n K' (ta G O a) w (2*M-1) (2*M-1)| ≤ 0.01 * K' := by
    intro a h1 h2
    have := xr_bound h hw a h1 h2 (2*M-1-1) (by omega)
    rw [show 2*M-1-1+1 = 2*M-1 by omega, show 2*M-1-1-(2*M-1-1) = 0 by omega] at this
    rw [abs_le] at this ⊢; constructor <;> linarith
  have w0 := abs_le.mp hw.w0
  have n1 := hw.n1; have n2 := hw.n2
  let g : ℝ → ℝ := fun a => n * a - w 0 - xr n K' (ta G O a) w (2*M-1) (2*M-1)
  have hg : ContinuousOn g (Set.Icc 0.9 1.1) := by
    apply Continuous.continuousOn
    exact ((continuous_const.mul continuous_id).sub continuous_const).sub (xr_cont _ _)
  have h1 : g 0.9 ≤ 0 := by have := abs_le.mp (hb 0.9 le_rfl (by norm_num)); simp only [g]; linarith
  have h2 : 0 ≤ g 1.1 := by have := abs_le.mp (hb 1.1 (by norm_num) le_rfl); simp only [g]; linarith
  obtain ⟨a, ha, hga⟩ := intermediate_value_Icc (by norm_num) hg ⟨h1, h2⟩
  exact ⟨a, ha.1, ha.2, by simp only [g] at hga; linarith⟩

theorem patch (h : Seqs M G O) (hM : 3 ≤ M) (hw : WB M G O n K' w) :
    ∃ (a : ℝ) (η : ℕ → ℝ) (f : ℕ → ℤ), 0 ≤ a ∧ a ≤ 2 ∧ (∀ i, |η i| ≤ 1/2) ∧
      (∀ i, i < 2*M-1 → |(f i : ℝ) - Xs G O i| ≤ Xs G O i / 4) ∧
      ∀ l : ℂ, l ≠ 0 → l^(2*M-1) * ((n:ℂ) * l + ∑ j ∈ range (2*M), (w j : ℂ) * (l⁻¹)^j + ((K':ℂ) + l) * ∑ i ∈ range (2*M-1), ((f i : ℝ) : ℂ) * (l⁻¹)^(i+1))
        = (n:ℂ) * aeval l (B (2*M)) + (n:ℂ) * a * aeval l (B (2*M-1)) + ∑ i ∈ range (2*M-1), (η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i)) := by
  obtain ⟨a, ha1, ha2, ha⟩ := exists_a h hw
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast h.G_a.M1
  have hK := hw.K1
  have hK0 : 0 < K' := by nlinarith
  set N := 2*M-1 with hN
  let x : ℕ → ℝ := fun i => xr n K' (ta G O a) w N (N-i)
  have x0 : x 0 = n * a - w 0 := ha
  have xN : x N = 0 := by simp only [x, Nat.sub_self, xr]
  have xrec : ∀ i, i < N → K' * x i + x (i+1) = n * ta G O a i - w (i+1) := by
    intro i hi
    have : x i = xr n K' (ta G O a) w N ((N-1-i)+1) := by simp only [x]; congr 1; omega
    rw [this, xr, show N-1-(N-1-i) = i by omega, show N-(N-1-i) = i+1 by omega]
    have e2 : x (i+1) = xr n K' (ta G O a) w N (N-1-i) := by simp only [x]; congr 1; omega
    rw [e2]; field_simp; ring
  have xb : ∀ i, i < N → |x i - Xs G O i| ≤ 0.15 * Xs G O i := by
    intro i hi
    have := xr_bound h hw a ha1 ha2 (N-1-i) (by omega)
    rw [show 2*M-1-1-(N-1-i) = i by omega] at this
    have e : x i = xr n K' (ta G O a) w N ((N-1-i)+1) := by simp only [x]; congr 1; omega
    rw [e]; exact this
  obtain ⟨η, hη, hf⟩ := round_all N x (gm N) (fun i hi => gm_diag i hi)
  choose! f hf using hf
  refine ⟨a, η, f, by linarith, by linarith, hη, ?_, ?_⟩
  · intro i hi
    have h1 := xb i hi
    have h2 := eta_sum h hM η hη i (by omega)
    have h3 := Xs_big h i (by omega)
    rw [hf i hi]; rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · intro l hl
    set z := l⁻¹ with hz
    have hlz : l * z = 1 := mul_inv_cancel₀ hl
    have bG : ∀ p, p < M+1 → bb (2*M) p = G p := by
      intro p hp; unfold bb; rw [show 2*M/2 = M by omega, h.G_c p (by omega)]
    have bO : ∀ p, p < M → bb N p = O p := by
      intro p hp; unfold bb; rw [show N/2 = M-1 by omega, h.O_c p (by omega)]
    have b1 : aeval l (B (2*M)) = l^N * (l + ∑ p ∈ range M, (G (p+1) : ℂ) * z^(2*p+1)) := by
      rw [Bz l hl, show 2*M/2+1 = M+1 by omega, sum_range_succ', bG 0 (by omega), h.G_a.h0]
      have : ∑ k ∈ range M, (bb (2*M) (k+1) : ℂ) * z^(2*(k+1)) = z * ∑ p ∈ range M, (G (p+1) : ℂ) * z^(2*p+1) := by
        rw [mul_sum]; refine sum_congr rfl fun p hp => ?_
        rw [mem_range] at hp; rw [bG (p+1) (by omega)]; ring
      rw [this, show 2*M = N+1 by omega, pow_succ]
      simp only [mul_zero, pow_zero]; push_cast
      linear_combination (l^N * ∑ p ∈ range M, (G (p+1) : ℂ) * z^(2*p+1)) * hlz
    have b2 : aeval l (B N) = l^N * (1 + ∑ p ∈ range (M-1), (O (p+1) : ℂ) * z^(2*p+2)) := by
      rw [Bz l hl, show N/2+1 = (M-1)+1 by omega, sum_range_succ', bO 0 (by omega), h.O_a.h0]
      have : ∑ k ∈ range (M-1), (bb N (k+1) : ℂ) * z^(2*(k+1)) = ∑ p ∈ range (M-1), (O (p+1) : ℂ) * z^(2*p+2) := by
        refine sum_congr rfl fun p hp => ?_
        rw [mem_range] at hp; rw [bO (p+1) (by omega)]; ring
      rw [this]; simp only [mul_zero, pow_zero]; push_cast; ring
    have b3 : ∀ i ∈ range N, (η i : ℂ) * (K' + l) * aeval l (B (2*M-2-i)) = l^N * ((K' + l) * (∑ j ∈ range N, ((η i * gm N i j : ℝ) : ℂ) * z^(j+1))) := by
      intro i hi
      rw [mem_range] at hi
      rw [show 2*M-2-i = N-1-i by omega, Bz l hl]
      have h1 := gm_sum N i hi z
      have h2 : l^(N-1-i) = l^N * z^(i+1) := by
        have : l^N = l^(N-1-i) * l^(i+1) := by rw [← pow_add]; congr 1; omega
        rw [this, mul_assoc, ← mul_pow, hlz, one_pow, mul_one]
      have h3 : ∑ j ∈ range N, ((η i * gm N i j : ℝ) : ℂ) * z^(j+1) = η i * ∑ j ∈ range N, (gm N i j : ℂ) * z^(j+1) := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
        push_cast; ring
      rw [h3, ← h1, h2]; ring
    have b4 : ∑ i ∈ range N, ((ta G O a i : ℝ) : ℂ) * z^(i+1) = ∑ p ∈ range M, (G (p+1) : ℂ) * z^(2*p+1) + a * ∑ p ∈ range (M-1), (O (p+1) : ℂ) * z^(2*p+2) := by
      rw [show N = 2*(M-1)+1 by omega, split_par, show M-1+1 = M by omega, mul_sum]
      congr 1
      · refine sum_congr rfl fun p _ => ?_
        unfold ta; rw [Xs_even, if_pos (by omega), one_mul]
      · refine sum_congr rfl fun p _ => ?_
        unfold ta; rw [Xs_odd, if_neg (by omega)]; push_cast; ring
    have b5 : ∑ i ∈ range N, ((f i : ℝ) : ℂ) * z^(i+1) = ∑ i ∈ range N, (x i : ℂ) * z^(i+1) + ∑ i ∈ range N, ∑ j ∈ range N, ((η i * gm N i j : ℝ) : ℂ) * z^(j+1) := by
      rw [sum_comm, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hf i hi]; push_cast; rw [add_mul, sum_mul]; congr 1
      refine sum_subset (range_subset_range.mpr hi) ?_
      intro i' _ h2; rw [mem_range] at h2
      have : gm N i' i = 0 := by unfold gm; rw [if_neg (by omega)]
      rw [this]; simp
    have b6 : l * ∑ i ∈ range N, (x i : ℂ) * z^(i+1) = x 0 + ∑ i ∈ range N, (x (i+1) : ℂ) * z^(i+1) := by
      have e1 : l * ∑ i ∈ range N, (x i : ℂ) * z^(i+1) = ∑ i ∈ range (N+1), (x i : ℂ) * z^i := by
        rw [sum_range_succ, xN, mul_sum]; simp only [Complex.ofReal_zero, zero_mul, add_zero]
        refine sum_congr rfl fun i _ => ?_
        rw [pow_succ]; linear_combination ((x i : ℂ) * z^i) * hlz
      rw [e1, sum_range_succ']; simp; ring
    have b7 : ∑ j ∈ range (2*M), (w j : ℂ) * z^j = w 0 + ∑ i ∈ range N, (w (i+1) : ℂ) * z^(i+1) := by
      rw [show 2*M = N+1 by omega, sum_range_succ']; simp; ring
    have b8 : K' * ∑ i ∈ range N, (x i : ℂ) * z^(i+1) + ∑ i ∈ range N, (x (i+1) : ℂ) * z^(i+1) = n * ∑ i ∈ range N, ((ta G O a i : ℝ) : ℂ) * z^(i+1) - ∑ i ∈ range N, (w (i+1) : ℂ) * z^(i+1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have := congrArg (fun r : ℝ => (r : ℂ)) (xrec i hi)
      push_cast at this
      linear_combination z^(i+1) * this
    have x0' : (x 0 : ℂ) = n * a - w 0 := by rw [x0]; push_cast; ring
    rw [sum_congr rfl b3, ← mul_sum, ← mul_sum, b1, b2, b5, b7]
    linear_combination l^N * b6 + l^N * b8 + l^N * x0' + l^N * n * b4
end
end CTLN
