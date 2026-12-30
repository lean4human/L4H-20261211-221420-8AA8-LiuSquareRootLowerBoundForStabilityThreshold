import Mathlib
open Finset
open scoped BigOperators
namespace CTLN
noncomputable section

/-- admissible sequences -/
structure Adm (M L : ℕ) (Γ : ℕ → ℝ) : Prop where
  LM : L ≤ M
  M1 : 1 ≤ M
  h0 : Γ 0 = 1
  big : ∀ l, 1 ≤ l → l ≤ L → 64 ≤ Γ l
  step : ∀ l, l < L → ((l:ℝ)+1) * Γ (l+1) ≤ 50000 * M * Γ l
  ch : ∀ a b, ((a+b).choose a : ℝ) * Γ (a+b) ≤ Γ a * Γ b
  qc : ∀ p i l, p ≤ i → i ≤ l → l ≤ L → min (Γ p) (Γ l) ≤ Γ i
  fact : ∀ l, (l.factorial : ℝ) * Γ l ≤ (50000 * M)^l

variable (Γ : ℕ → ℝ)

def AA (l : ℕ) : ℕ := Nat.log 2 ⌊Γ l / 64⌋₊
def aa : ℕ → ℕ
  | 0 => 0
  | (l+1) => min (AA Γ (l+1)) (AA Γ l)
def ss (l : ℕ) : ℕ := aa Γ l + 2^(AA Γ l - aa Γ l)
/-- number of indices at level `l` used by the digit nodes of level `l+1` -/
def tt (l : ℕ) : ℕ := min (aa Γ (l+1)) (aa Γ l) + 2^(aa Γ (l+1) - aa Γ l)
/-- number of digit nodes at level `l+1` -/
def dd (l : ℕ) : ℕ := ⌈2 * Γ (l+1) / 2^(aa Γ (l+1))⌉₊
def ex (l i : ℕ) : ℕ := min i (aa Γ l)
/-- parents at level `l` of an index of exponent `e` at level `l+1` -/
def par (l e : ℕ) : Finset ℕ := Ico (min e (aa Γ l)) (min e (aa Γ l) + 2^(e - aa Γ l))
/-- number of walks from level `p` into index `i` of level `p+k` -/
def walk (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | (k+1), i => ∑ j ∈ par Γ (p+k) (ex Γ (p+k+1) i), walk p k j

lemma aa_le (l : ℕ) : aa Γ l ≤ AA Γ l := by cases l <;> simp [aa]

lemma sum_pre (a n : ℕ) : ∑ i ∈ range n, 2^(min i a) + 1 = if n ≤ a then 2^n else 2^a * (1 + (n - a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_right_comm, ih]
    rcases Nat.lt_trichotomy n a with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), min_eq_left (by omega)]; ring
    · subst h; simp; ring
    · rw [if_neg (by omega), if_neg (by omega), min_eq_right (by omega)]
      have : n + 1 - a = (n - a) + 1 := by omega
      rw [this]; ring

lemma sum_par (l e : ℕ) : ∑ j ∈ par Γ l e, 2^(ex Γ l j) = 2^e := by
  unfold par ex
  rcases Nat.lt_or_ge e (aa Γ l) with h | h
  · rw [min_eq_left h.le, Nat.sub_eq_zero_of_le h.le, pow_zero, Nat.Ico_succ_singleton]
    simp [min_eq_left h.le]
  · rw [min_eq_right h]
    rw [sum_congr rfl (g := fun _ => 2^(aa Γ l)) (fun j hj => by rw [mem_Ico] at hj; rw [min_eq_right hj.1])]
    rw [sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left, ← pow_add]; congr 1; omega

lemma par_nonempty (l e : ℕ) : (min e (aa Γ l)) ∈ par Γ l e := by
  unfold par; rw [mem_Ico]; have : 0 < 2^(e - aa Γ l) := by positivity
  omega

lemma par_lt {l i j : ℕ} (hj : j ∈ par Γ l (ex Γ (l+1) i)) : j < ss Γ l := by
  unfold par ex at hj; rw [mem_Ico] at hj; unfold ss
  have h1 : aa Γ (l+1) ≤ AA Γ l := by simp [aa]
  have h3 := aa_le Γ l
  rcases Nat.lt_or_ge (min i (aa Γ (l+1))) (aa Γ l) with h | h
  · have : min i (aa Γ (l+1)) - aa Γ l = 0 := by omega
    rw [this] at hj; have : 0 < 2^(AA Γ l - aa Γ l) := by positivity
    omega
  · have : 2^(min i (aa Γ (l+1)) - aa Γ l) ≤ 2^(AA Γ l - aa Γ l) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma tt_le (l : ℕ) : tt Γ l ≤ ss Γ l := by
  unfold tt ss
  have h1 : aa Γ (l+1) ≤ AA Γ l := by simp [aa]
  have : 2^(aa Γ (l+1) - aa Γ l) ≤ 2^(AA Γ l - aa Γ l) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma tt_pos (l : ℕ) : 0 < tt Γ l := by unfold tt; have : 0 < 2^(aa Γ (l+1) - aa Γ l) := by positivity
                                        omega

lemma sum_tt (l : ℕ) : 2^(aa Γ (l+1)) ≤ ∑ i ∈ range (tt Γ l), 2^(ex Γ l i) ∧ ∑ i ∈ range (tt Γ l), 2^(ex Γ l i) ≤ 2 * 2^(aa Γ (l+1)) := by
  have h := sum_pre (aa Γ l) (tt Γ l)
  unfold ex
  rcases Nat.lt_or_ge (aa Γ (l+1)) (aa Γ l) with h1 | h1
  · have : tt Γ l = aa Γ (l+1) + 1 := by unfold tt; rw [min_eq_left h1.le, Nat.sub_eq_zero_of_le h1.le, pow_zero]
    rw [this] at h ⊢; rw [if_pos (by omega), pow_succ] at h
    have : 1 ≤ 2^(aa Γ (l+1)) := Nat.one_le_two_pow
    omega
  · have e : tt Γ l = aa Γ l + 2^(aa Γ (l+1) - aa Γ l) := by unfold tt; rw [min_eq_right h1]
    have h2 : 0 < 2^(aa Γ (l+1) - aa Γ l) := by positivity
    rw [if_neg (by omega)] at h
    have e2 : tt Γ l - aa Γ l = 2^(aa Γ (l+1) - aa Γ l) := by omega
    rw [e2, mul_add, ← pow_add, show aa Γ l + (aa Γ (l+1) - aa Γ l) = aa Γ (l+1) by omega] at h
    have h3 : 1 ≤ 2^(aa Γ l) := Nat.one_le_two_pow
    have h4 : 2^(aa Γ l) ≤ 2^(aa Γ (l+1)) := Nat.pow_le_pow_right (by norm_num) h1
    omega

lemma sum_ss (l : ℕ) : ∑ i ∈ range (ss Γ l), 2^(ex Γ l i) ≤ 2 * 2^(AA Γ l) := by
  have h := sum_pre (aa Γ l) (ss Γ l)
  unfold ex
  have h2 : 0 < 2^(AA Γ l - aa Γ l) := by positivity
  have h1 := aa_le Γ l
  have e : ss Γ l = aa Γ l + 2^(AA Γ l - aa Γ l) := rfl
  rw [if_neg (by omega)] at h
  have e2 : ss Γ l - aa Γ l = 2^(AA Γ l - aa Γ l) := by omega
  rw [e2, mul_add, ← pow_add, show aa Γ l + (AA Γ l - aa Γ l) = AA Γ l by omega] at h
  have h4 : 2^(aa Γ l) ≤ 2^(AA Γ l) := Nat.pow_le_pow_right (by norm_num) h1
  omega

/-- subset sums with prescribed value -/
lemma subset_sum (v : ℕ → ℕ) (hv : ∀ i, v i ≤ 1 + ∑ j ∈ range i, v j) (n t : ℕ) (ht : t ≤ ∑ j ∈ range n, v j) :
    ∃ σ : ℕ → Bool, ∑ j ∈ range n, (if σ j then v j else 0) = t := by
  induction n generalizing t with
  | zero => exact ⟨fun _ => false, by simp at ht ⊢; omega⟩
  | succ n ih =>
    rw [sum_range_succ] at ht
    rcases Nat.lt_or_ge (∑ j ∈ range n, v j) t with h | h
    · obtain ⟨σ, hσ⟩ := ih (t - v n) (by omega)
      have h1 := hv n
      refine ⟨Function.update σ n true, ?_⟩
      rw [sum_range_succ, sum_congr rfl (g := fun j => if σ j then v j else 0) (fun j hj => by
        rw [mem_range] at hj; rw [Function.update_of_ne (by omega)]), hσ]
      simp; omega
    · obtain ⟨σ, hσ⟩ := ih t h
      refine ⟨Function.update σ n false, ?_⟩
      rw [sum_range_succ, sum_congr rfl (g := fun j => if σ j then v j else 0) (fun j hj => by
        rw [mem_range] at hj; rw [Function.update_of_ne (by omega)]), hσ]
      simp

lemma digits (v : ℕ → ℕ) (hv : ∀ i, v i ≤ 1 + ∑ j ∈ range i, v j) (n d t : ℕ) (ht : t ≤ d * ∑ j ∈ range n, v j) :
    ∃ σ : ℕ → ℕ → Bool, ∑ i ∈ range d, ∑ j ∈ range n, (if σ i j then v j else 0) = t := by
  induction d generalizing t with
  | zero => exact ⟨fun _ _ => false, by simp at ht ⊢; omega⟩
  | succ d ih =>
    set V := ∑ j ∈ range n, v j
    have hV : (d+1)*V = d*V+V := by ring
    obtain ⟨σ1, h1⟩ := subset_sum v hv n (min t V) (min_le_right _ _)
    obtain ⟨σ, hσ⟩ := ih (t - min t V) (by omega)
    refine ⟨Function.update σ d σ1, ?_⟩
    rw [sum_range_succ, sum_congr rfl (g := fun i => ∑ j ∈ range n, (if σ i j then v j else 0)) (fun j hj => by
        rw [mem_range] at hj; rw [Function.update_of_ne (by omega)]), hσ]
    simp only [Function.update_self]; rw [h1]; omega

lemma vals_ok (l i : ℕ) : 2^(ex Γ l i) ≤ 1 + ∑ j ∈ range i, 2^(ex Γ l j) := by
  have h := sum_pre (aa Γ l) i
  unfold ex; rw [add_comm, h]
  split_ifs with h1
  · rw [min_eq_left h1]
  · rw [min_eq_right (by omega)]; exact Nat.le_mul_of_pos_right _ (by omega)

variable {Γ} {M L : ℕ}

lemma AA_low (l : ℕ) : Γ l ≤ 128 * 2^(AA Γ l) := by
  have h1 : ⌊Γ l / 64⌋₊ < 2^(AA Γ l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : Γ l / 64 < ((2^(AA Γ l + 1) : ℕ) : ℝ) := Nat.lt_of_floor_lt h1
  push_cast at h2; rw [pow_succ] at h2; linarith

lemma AA_up (h : Adm M L Γ) (l : ℕ) (h1 : 1 ≤ l) (h2 : l ≤ L) : 64 * 2^(AA Γ l) ≤ Γ l := by
  have h3 := h.big l h1 h2
  have h4 : ⌊Γ l / 64⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Γ l / 64⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega
  have h5 : 2^(AA Γ l) ≤ ⌊Γ l / 64⌋₊ := Nat.pow_log_le_self 2 h4
  have h6 : ((2^(AA Γ l) : ℕ) : ℝ) ≤ Γ l / 64 := (Nat.cast_le.mpr h5).trans (Nat.floor_le (by linarith))
  push_cast at h6; linarith

lemma AA0 (h : Adm M L Γ) : AA Γ 0 = 0 := by
  unfold AA; rw [h.h0]; norm_num

lemma Gpos (h : Adm M L Γ) (l : ℕ) (h2 : l ≤ L) : 1 ≤ Γ l := by
  rcases Nat.eq_zero_or_pos l with h1 | h1
  · rw [h1, h.h0]
  · linarith [h.big l h1 h2]

lemma AA_qc (h : Adm M L Γ) (p i l : ℕ) (h1 : p ≤ i) (h2 : i ≤ l) (h3 : l ≤ L) : min (AA Γ p) (AA Γ l) ≤ AA Γ i := by
  have := h.qc p i l h1 h2 h3
  rcases min_le_iff.mp this with h4 | h4
  · exact (min_le_left _ _).trans (Nat.log_mono_right (Nat.floor_mono (by linarith)))
  · exact (min_le_right _ _).trans (Nat.log_mono_right (Nat.floor_mono (by linarith)))

lemma walk_le (h : Adm M L Γ) (p k i : ℕ) (hL : p + 1 + k ≤ L) : walk Γ (p+1) k i ≤ 2^(ex Γ (p+1+k) i - AA Γ p) := by
  induction k generalizing i with
  | zero => simp only [walk]; exact Nat.one_le_two_pow
  | succ k ih =>
    simp only [walk]
    set e := ex Γ (p+1+k+1) i with he
    have he1 : e ≤ aa Γ (p+1+k+1) := by rw [he]; exact min_le_right _ _
    have h1 : aa Γ (p+1+k+1) ≤ AA Γ (p+1+k) := by simp [aa]
    have h2 : aa Γ (p+1+k) = min (AA Γ (p+1+k)) (AA Γ (p+k)) := by
      rw [show p+1+k = (p+k)+1 by ring]; rfl
    have h3 := AA_qc h p (p+k) (p+1+k) (by omega) (by omega) (by omega)
    refine (sum_le_sum fun j _ => ih j (by omega)).trans ?_
    unfold par ex
    set a := aa Γ (p+1+k)
    rcases Nat.lt_or_ge e a with h4 | h4
    · rw [min_eq_left h4.le, Nat.sub_eq_zero_of_le h4.le, pow_zero, Nat.Ico_succ_singleton]
      simp only [sum_singleton]; rw [min_eq_left h4.le]
      exact le_of_eq rfl
    · rw [min_eq_right h4]
      rw [sum_congr rfl (g := fun _ => 2^(a - AA Γ p)) (fun j hj => by rw [mem_Ico] at hj; rw [min_eq_right hj.1])]
      rw [sum_const, Nat.card_Ico, smul_eq_mul, Nat.add_sub_cancel_left, ← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      show e - a + (a - AA Γ p) ≤ e - AA Γ p
      omega

lemma pow_sub_le (e q : ℕ) : ((2^(e-q) : ℕ) : ℝ) ≤ 1 + 2^e / 2^q := by
  push_cast
  rcases Nat.lt_or_ge e q with h | h
  · rw [Nat.sub_eq_zero_of_le h.le]; have : (0:ℝ) ≤ 2^e/2^q := by positivity
    simp; positivity
  · rw [pow_sub₀ _ (by norm_num) h, ← div_eq_mul_inv]; linarith

lemma walk_sum (h : Adm M L Γ) (p k n : ℕ) (hL : p + 1 + k ≤ L) (B : ℝ) (hB : ((∑ i ∈ range n, 2^(ex Γ (p+1+k) i) : ℕ) : ℝ) ≤ B) :
    ((∑ i ∈ range n, walk Γ (p+1) k i : ℕ) : ℝ) ≤ n + 128 * B / Γ p := by
  have hG := Gpos h p (by omega)
  have h1 : ((∑ i ∈ range n, walk Γ (p+1) k i : ℕ) : ℝ) ≤ ∑ i ∈ range n, (1 + 2^(ex Γ (p+1+k) i) / 2^(AA Γ p) : ℝ) := by
    push_cast
    refine sum_le_sum fun i _ => ?_
    exact (Nat.cast_le.mpr (walk_le h p k i hL)).trans (pow_sub_le _ _)
  refine h1.trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_div]
  push_cast at hB
  have h2 := AA_low (Γ := Γ) p
  have h3 : (0:ℝ) < 2^(AA Γ p) := by positivity
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have : (∑ i ∈ range n, (2:ℝ)^(ex Γ (p+1+k) i)) / 2^(AA Γ p) ≤ 128 * B / Γ p := by
    rw [div_le_div_iff₀ h3 (by linarith)]
    calc _ ≤ B * (128 * 2^(AA Γ p)) := mul_le_mul hB h2 (by linarith) hB0
      _ = _ := by ring
  linarith

end
end CTLN
