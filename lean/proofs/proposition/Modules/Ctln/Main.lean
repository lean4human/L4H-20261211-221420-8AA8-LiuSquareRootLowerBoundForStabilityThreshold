import Ctln.Assemble
open Polynomial Finset
open scoped BigOperators
namespace CTLN
noncomputable section
open scoped Classical

variable {M : ℕ} {G O : ℕ → ℝ}

/-- digit-independent part of the hub counts -/
lemma const_small (h : Seqs M G O) (hM : 10^16 ≤ M) (j : ℕ) (hj : j < M) :
    (if j = 0 then 2 else tot G 1 (j-1) + tot O 0 (j-1)) ≤ G (j+1) / 4 := by
  have hMr : (10^16:ℝ) ≤ M := by exact_mod_cast hM
  have hG := h.G_a.big (j+1) (by omega) (by omega)
  split_ifs with h0
  · linarith
  · rcases Nat.lt_or_ge j 2 with h2 | h2
    · have : j = 1 := by omega
      subst this
      have a1 := small_sz h.G_a 1 (by omega)
      have a2 := small_sz h.O_a 0 (by omega)
      have a3 := h.G2 2 le_rfl (by omega)
      simp only [Nat.sub_self, tot]
      norm_num at a1 a2 ⊢
      nlinarith
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j-2, by omega⟩
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 + 1 = k + 3 by ring] at *
      have t := tots h (k+1) (by omega)
      rw [show k+1+2 = k+3 by ring] at t
      have s1 := sz_le h.G_a (1+(k+1)) (by omega)
      have s2 := sz_le h.O_a (k+1) (by omega)
      have a3 := h.G3 (k+3) (by omega) (by omega)
      have a4 : 20000 ≤ G 1 := by have := h.X1 0 (by omega); rw [h.O_a.h0] at this; simpa using this
      have a5 : 776 * (G (k+3) / G 1) ≤ 0.04 * G (k+3) := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
      have a6 : 2 * 10^13 * (M:ℝ)^2 ≤ 0.01 * (M:ℝ)^3 := by
        have : (M:ℝ)^3 = M * (M:ℝ)^2 := by ring
        rw [this]; have : 0 ≤ (M:ℝ)^2 := by positivity
        nlinarith
      linarith [t.1, t.2]

lemma shiftM (F : ℕ → ℂ) (M : ℕ) (hM : 1 ≤ M) : ∑ j ∈ range M, F j = ∑ j ∈ range (M-1), F (j+1) + F 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m+1 := ⟨M-1, by omega⟩
  rw [sum_range_succ', Nat.add_sub_cancel]

lemma split_even (F : ℕ → ℂ) (k : ℕ) : ∑ i ∈ range (2*k), F i = ∑ p ∈ range k, (F (2*p) + F (2*p+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 2*(k+1) = 2*k+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ _ k]; ring

/-- the abstract vertex set -/
abbrev VV (M : ℕ) (G O : ℕ → ℝ) (K : ℕ) := Vtx (AT (Nd G M) (Nd O (M-1))) K

theorem main_net (M : ℕ) (hM : 10^16 ≤ M) : ∃ G O : ℕ → ℝ, Seqs M G O ∧ ∀ K : ℕ, 10^17 * (M:ℝ)^2 ≤ K →
    ∃ N : Matrix (VV M G O K) (VV M G O K) ℝ, (∀ i j, N i j = 0 ∨ N i j = 1) ∧ (∀ i, N i i = 0) ∧ (∃ i j, i ≠ j ∧ N i j = 1) ∧
      (∃ v : VV M G O K → ℝ, (∀ i, 0 < v i) ∧ ∀ i, v i + (M:ℝ)/100 * (Matrix.mulVec N v) i = 1) ∧ NoBad N ((M:ℝ)/100) := by
  obtain ⟨G, O, h⟩ := exists_seqs M (by omega)
  refine ⟨G, O, h, fun K hK => ?_⟩
  have hMr : (10^16:ℝ) ≤ M := by exact_mod_cast hM
  set K' : ℝ := K + cA M G O + 1 with hK'
  set n : ℝ := K + 2 * cA M G O + 1 with hn
  have hw := ww_WB h (by omega) K hK
  obtain ⟨a, η, f, ha0, ha2, hη, hf, hid⟩ := patch h (by omega) hw
  -- constants
  have hA0G := AA0 h.G_a
  have hA0O := AA0 h.O_a
  choose cG hcG using fun k => tot_nat (Γ := G) 1 k
  choose cO hcO using fun k => tot_nat (Γ := O) 0 k
  let ce : ℕ → ℕ := fun j => (if j = 0 then 2 else cG (j-1) + cO (j-1)) + ∑ i ∈ range (ss G (j+1)), 2^(ex G (j+1) i)
  let co : ℕ → ℕ := fun j => ∑ i ∈ range (ss O (j+1)), 2^(ex O (j+1) i)
  have ce_le : ∀ j, j < M → (ce j : ℝ) ≤ G (j+1) / 2 := by
    intro j hj
    have h1 := const_small h hM j hj
    have h2 := ss_val h.G_a j hj
    have hG := h.G_a.big (j+1) (by omega) (by omega)
    have h3 : (ce j : ℝ) = (if j = 0 then 2 else tot G 1 (j-1) + tot O 0 (j-1)) + ((∑ i ∈ range (ss G (j+1)), 2^(ex G (j+1) i) : ℕ) : ℝ) := by
      simp only [ce]; rw [Nat.cast_add]; congr 1
      split_ifs
      · norm_num
      · rw [Nat.cast_add, hcG, hcO]
    rw [h3]; linarith
  have co_le : ∀ j, j < M - 1 → (co j : ℝ) ≤ O (j+1) / 2 := by
    intro j hj
    have h2 := ss_val h.O_a j hj
    have hG := h.O_a.big (j+1) (by omega) (by omega)
    simp only [co]; linarith
  let te : ℕ → ℕ := fun j => (f (2*j) - ce j).toNat
  let tO : ℕ → ℕ := fun j => (f (2*j+1) - co j).toNat
  have hte : ∀ j, j < M → ((te j : ℤ) = f (2*j) - ce j) ∧ (te j : ℝ) ≤ 2 * G (j+1) := by
    intro j hj
    have h1 := hf (2*j) (by omega); rw [Xs_even, abs_le] at h1
    have h2 := ce_le j hj
    have hG := h.G_a.big (j+1) (by omega) (by omega)
    have h3 : (0:ℤ) ≤ f (2*j) - ce j := by
      have : (0:ℝ) ≤ ((f (2*j) - ce j : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h4 : (te j : ℤ) = f (2*j) - ce j := Int.toNat_of_nonneg h3
    refine ⟨h4, ?_⟩
    have h5 : ((te j : ℤ) : ℝ) = f (2*j) - ce j := by rw [h4]; push_cast; ring
    have h6 : (0:ℝ) ≤ ce j := Nat.cast_nonneg _
    have h7 : ((te j : ℤ) : ℝ) = (te j : ℝ) := by norm_cast
    rw [← h7, h5]; linarith
  have htO : ∀ j, j < M - 1 → ((tO j : ℤ) = f (2*j+1) - co j) ∧ (tO j : ℝ) ≤ 2 * O (j+1) := by
    intro j hj
    have h1 := hf (2*j+1) (by omega); rw [Xs_odd, abs_le] at h1
    have h2 := co_le j hj
    have hG := h.O_a.big (j+1) (by omega) (by omega)
    have h3 : (0:ℤ) ≤ f (2*j+1) - co j := by
      have : (0:ℝ) ≤ ((f (2*j+1) - co j : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h4 : (tO j : ℤ) = f (2*j+1) - co j := Int.toNat_of_nonneg h3
    refine ⟨h4, ?_⟩
    have h5 : ((tO j : ℤ) : ℝ) = f (2*j+1) - co j := by rw [h4]; push_cast; ring
    have h6 : (0:ℝ) ≤ co j := Nat.cast_nonneg _
    have h7 : ((tO j : ℤ) : ℝ) = (tO j : ℝ) := by norm_cast
    rw [← h7, h5]; linarith
  obtain ⟨σe, hσe⟩ := choose_digits h.G_a te (fun j hj => (hte j hj).2)
  obtain ⟨σo, hσo⟩ := choose_digits h.O_a tO (fun j hj => (htO j hj).2)
  let e := net G M σe hA0G
  let o := net O (M-1) σo hA0O
  have eL : e.L = M := rfl
  have oL : o.L = M-1 := rfl
  -- counts
  have cU : ∀ j, j < M → (∑ b, if e.lev b = j then e.U b else 0) = ∑ i ∈ range (ss G (j+1)), 2^(ex G (j+1) i) + te j := by
    intro j hj; rw [← hσe j hj]; exact lev_U σe hA0G j hj
  have cUo : ∀ j, j < M-1 → (∑ b, if o.lev b = j then o.U b else 0) = co j + tO j := by
    intro j hj; rw [← hσo j hj]; exact lev_U σo hA0O j hj
  have cW : ∀ k, k + 1 < M → (∑ b, if e.lev b = k + 1 then e.W 1 b else 0) = cG k := by
    intro k hk
    have := lev_W (L := M) σe hA0G 1 k (by omega)
    rw [← hcG k] at this
    rw [show 1 + k = k + 1 by ring] at this; exact_mod_cast this
  have cW0 : (∑ b, if e.lev b = 0 then e.W 1 b else 0) = 0 := by
    apply sum_eq_zero; intro b _; split_ifs with hb
    · exact e.W0 1 b (by omega)
    · rfl
  have cV : ∀ k, k < M - 1 → (∑ b, if o.lev b = k then o.W 0 b else 0) = cO k := by
    intro k hk
    have := lev_W (L := M-1) σo hA0O 0 k (by omega)
    rw [← hcO k] at this
    rw [show 0 + k = k by ring] at this; exact_mod_cast this
  let A := AT (Nd G M) (Nd O (M-1))
  have hc2 : (2:ℝ) < (M:ℝ)/100 := by rw [lt_div_iff₀ (by norm_num)]; linarith
  refine ⟨netN (SS e o) (DD o) (HH e) K, netN_01 _ _ _ _, ?_, ?_, net_pos (SS e o) (DD o) (HH e) K (rk e o) (rk_S e o) (fun a b hd => rk_S e o a b (D_S e o a b hd)) (D_S e o)
    ⟨.inl 0, by simp [HH]⟩ (cover e o) ((M:ℝ)/100) hc2, ?_⟩
  · intro i
    rcases i with i | i | i | i
    · rfl
    · rfl
    · rfl
    · show (if DD o i i then (1:ℝ) else 0) = 0
      rw [if_neg]; intro hd; have := rk_S e o i i (D_S e o i i hd); omega
  · exact ⟨.inr (.inr (.inl (.inl 0))), .inl (), by simp, rfl⟩
  refine net_noBad (SS e o) (DD o) (HH e) K (rk e o) (rk_S e o) (fun a b hd => rk_S e o a b (D_S e o a b hd)) _ (by linarith) ?_
  intro l hl
  have hl' : l.re ≤ -100/M := by
    have e1 : (-1:ℝ)/((M:ℝ)/100) = -100/M := by field_simp
    rw [e1] at hl; exact hl
  have hl0 : l ≠ 0 := by
    intro h0; rw [h0] at hl'; simp only [Complex.zero_re] at hl'
    have : (-100:ℝ)/M < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
    linarith
  obtain ⟨k, hh', hk, hhh, sk, sh⟩ := adj e o l hl0
  refine ⟨k, hh', hk, hhh, ?_⟩
  have hz := zero_free M (by omega) n K' a (by rw [hn]; have : (0:ℝ) ≤ cA M G O := Nat.cast_nonneg _
                                               nlinarith) (by positivity) (by rw [hn, hK']; have : (0:ℝ) ≤ cA M G O := Nat.cast_nonneg _
                                                                              linarith) ha0 ha2 η hη l hl'
  rw [← hid l hl0] at hz
  have hz2 := right_ne_zero_of_mul hz
  convert hz2 using 1
  set z := l⁻¹ with hzdef
  have hlz : l * z = 1 := mul_inv_cancel₀ hl0
  have hy : (l^2)⁻¹ = z^2 := by rw [hzdef, inv_pow]
  rw [hy] at sk sh ⊢
  -- sum of k
  have sk2 : ∑ b, k b = ∑ i ∈ range (2*M-1), ((f i : ℝ) : ℂ) * z^i := by
    rw [sk, eL, oL, show 2*M-1 = 2*(M-1)+1 by omega, split_par, show M-1+1 = M by omega]
    have q1 : ∑ p ∈ range M, ((f (2*p) : ℝ) : ℂ) * z^(2*p) = ∑ p ∈ range M, (if p = 0 then (2:ℂ) else cO (p-1)) * (z^2)^p + ∑ p ∈ range M, (z^2)^p * ((∑ b, if e.lev b = p then e.U b + e.W 1 b else 0 : ℕ) : ℂ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      have r1 : (∑ b, if e.lev b = p then e.U b + e.W 1 b else 0) = (∑ b, if e.lev b = p then e.U b else 0) + ∑ b, if e.lev b = p then e.W 1 b else 0 := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_; split_ifs <;> rfl
      have r2 : ((f (2*p) : ℝ) : ℂ) = ((ce p + te p : ℕ) : ℂ) := by
        have : f (2*p) = ((ce p + te p : ℕ) : ℤ) := by push_cast; have := (hte p hp).1; omega
        rw [this]; push_cast; rfl
      rw [r1, r2, cU p hp, ← pow_mul]
      rcases p with _ | p
      · rw [cW0]; simp only [ce]; push_cast; simp; ring
      · rw [cW p hp]; simp only [ce]; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]; push_cast; ring
    have q2 : ∑ p ∈ range (M-1), ((f (2*p+1) : ℝ) : ℂ) * z^(2*p+1) = ∑ j ∈ range (M-1), z * (z^2)^j * ((∑ b, if o.lev b = j then o.U b else 0 : ℕ) : ℂ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      have r2 : ((f (2*p+1) : ℝ) : ℂ) = ((co p + tO p : ℕ) : ℂ) := by
        have : f (2*p+1) = ((co p + tO p : ℕ) : ℤ) := by push_cast; have := (htO p hp).1; omega
        rw [this]; push_cast; rfl
      rw [r2, cUo p hp, ← pow_mul]; ring
    have q3 : ∑ p ∈ range M, (if p = 0 then (2:ℂ) else cO (p-1)) * (z^2)^p = 2 + ∑ j ∈ range (M-1), (z^2)^(j+1) * ((∑ b, if o.lev b = j then o.W 0 b else 0 : ℕ) : ℂ) := by
      conv_lhs => rw [show M = (M-1)+1 by omega]
      rw [sum_range_succ', add_comm]; congr 1
      · simp
      · refine sum_congr rfl fun p hp => ?_
        rw [mem_range] at hp
        rw [cV p hp, if_neg (by omega), Nat.add_sub_cancel]; ring
    rw [q1, q2, q3]; ring
  have sh2 : ∑ b, hh' b = cA M G O * l + ∑ j ∈ range (2*M-2), (hh M G O j : ℂ) * z^j := by
    rw [sh, eL, oL, show 2*M-2 = 2*(M-1) by omega, split_even]
    have q0 : ∀ j, ((∑ b, e.q j b : ℕ) : ℂ) = ((∑ p ∈ range (M-(j+1)), tot G p (j+1) : ℝ) : ℂ) := by
      intro j; rw [← sum_q σe hA0G j]; push_cast; rfl
    have q0' : ∀ j, ((∑ b, o.q j b : ℕ) : ℂ) = ((∑ p ∈ range (M-1-(j+1)), tot O p (j+1) : ℝ) : ℂ) := by
      intro j; rw [← sum_q σo hA0O j]; push_cast; rfl
    have q1 : ∑ j ∈ range M, (z^2)^j * ((∑ b, e.q j b : ℕ) : ℂ) = ∑ j ∈ range (M-1), (z^2)^j * ((∑ p ∈ range (M-(j+1)), tot G p (j+1) : ℝ) : ℂ) := by
      simp only [q0]
      conv_lhs => rw [show M = (M-1)+1 by omega]
      rw [sum_range_succ, show M - 1 + 1 = M by omega, Nat.sub_self]; simp
    have q2 : ∑ j ∈ range M, (if j = 0 then 0 else (z^2)^(j-1)) * ((∑ b, if e.lev b = j then e.W 1 b else 0 : ℕ) : ℂ) = ∑ j ∈ range (M-1), (z^2)^j * ((tot G 1 j : ℝ) : ℂ) := by
      rw [shiftM _ M (by omega), if_pos rfl, zero_mul, add_zero]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      rw [cW p (by omega), if_neg (by omega), Nat.add_sub_cancel, ← hcG p]; push_cast; rfl
    have q3 : ∑ j ∈ range (M-1), (z^2)^j * ((∑ b, if o.lev b = j then o.W 0 b else 0 : ℕ) : ℂ) = ∑ j ∈ range (M-1), (z^2)^j * ((tot O 0 j : ℝ) : ℂ) := by
      refine sum_congr rfl fun p hp => ?_
      rw [mem_range] at hp
      rw [cV p hp, ← hcO p]; push_cast; rfl
    simp only [q0'] at *
    rw [q1, q2, q3, show (Fintype.card (AT (Nd G M) (Nd O (M-1))) : ℂ) = cA M G O from rfl]
    simp only [add_assoc]; congr 1
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    have h1 : hh M G O (2*p) = hc M G O 3 p := by unfold hh; rw [if_pos (by omega)]; congr 1; omega
    have h2 : hh M G O (2*p+1) = hc M G O 2 p := by unfold hh; rw [if_neg (by omega)]; congr 1; omega
    rw [h1, h2]; unfold hc; rw [if_pos (by omega), if_pos (by omega), pow_succ, pow_mul]
    push_cast; ring
  rw [hsum M (by omega), sk2, sh2]
  have p1 : ∑ i ∈ range (2*M-1), ((f i : ℝ) : ℂ) * z^(i+1) = z * ∑ i ∈ range (2*M-1), ((f i : ℝ) : ℂ) * z^i := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring
  rw [p1]
  set F := ∑ i ∈ range (2*M-1), ((f i : ℝ) : ℂ) * z^i
  set H := ∑ j ∈ range (2*M-2), (hh M G O j : ℂ) * z^j
  have hcard : (Fintype.card (AT (Nd G M) (Nd O (M-1))) : ℂ) = cA M G O := rfl
  unfold Feq
  rw [hcard]
  have hn' : (n:ℂ) = K + 2 * cA M G O + 1 := by rw [hn]; push_cast; ring
  have hK'' : (K':ℂ) = K + cA M G O + 1 := by rw [hK']; push_cast; ring
  rw [hn', hK'']
  linear_combination (((K:ℂ) + cA M G O + 1 + l) * z * F + (cA M G O * l + H) * (l*z+1+z) + cA M G O * (1+z)) * hlz
end
end CTLN
