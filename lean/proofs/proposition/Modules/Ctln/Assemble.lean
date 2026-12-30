import Ctln.Patch
import Ctln.Concrete
open Polynomial Finset
open scoped BigOperators
namespace CTLN
noncomputable section
open scoped Classical

variable {Γ : ℕ → ℝ} {M L : ℕ} {G O : ℕ → ℝ}

lemma tot_nat (p k : ℕ) : ∃ c : ℕ, (c:ℝ) = tot Γ p k := by
  rcases k with _ | k
  · exact ⟨2 * ss Γ (p+1) + dd Γ p, by simp [tot]⟩
  · exact ⟨2 * (∑ i ∈ range (ss Γ (p+1+(k+1))), walk Γ (p+1) (k+1) i)
      + dd Γ (p+1+k) * (∑ i ∈ range (tt Γ (p+1+k)), walk Γ (p+1) k i), by simp only [tot]; push_cast; ring⟩

lemma choose_digits (h : Adm M L Γ) (t : ℕ → ℕ) (ht : ∀ j, j < L → (t j : ℝ) ≤ 2 * Γ (j+1)) :
    ∃ σ : ℕ → ℕ → ℕ → Bool, ∀ j, j < L → ∑ d ∈ range (dd Γ j), ∑ i ∈ range (tt Γ j), (if σ j d i = true then 2^(ex Γ j i) else 0) = t j := by
  have : ∀ j, ∃ σ : ℕ → ℕ → Bool, j < L → ∑ d ∈ range (dd Γ j), ∑ i ∈ range (tt Γ j), (if σ d i = true then 2^(ex Γ j i) else 0) = t j := by
    intro j
    by_cases hj : j < L
    · have h1 := (dd_pow h j hj).2
      have h2 := (sum_tt Γ j).1
      have h3 : t j ≤ dd Γ j * ∑ i ∈ range (tt Γ j), 2^(ex Γ j i) := by
        have h4 : (dd Γ j : ℝ) * 2^(aa Γ (j+1)) ≤ dd Γ j * ((∑ i ∈ range (tt Γ j), 2^(ex Γ j i) : ℕ) : ℝ) := by
          gcongr; exact_mod_cast h2
        have h5 := (ht j hj).trans (h1.trans h4)
        exact_mod_cast h5
      obtain ⟨σ, hσ⟩ := digits (fun i => 2^(ex Γ j i)) (vals_ok Γ j) (tt Γ j) (dd Γ j) (t j) h3
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨fun _ _ => false, fun h => absurd h hj⟩
  choose σ hσ using this
  exact ⟨σ, fun j hj => hσ j hj⟩

lemma ss_val (h : Adm M L Γ) (j : ℕ) (hj : j < L) : ((∑ i ∈ range (ss Γ (j+1)), 2^(ex Γ (j+1) i) : ℕ) : ℝ) ≤ Γ (j+1) / 32 := by
  have h1 : ((∑ i ∈ range (ss Γ (j+1)), 2^(ex Γ (j+1) i) : ℕ) : ℝ) ≤ ((2 * 2^(AA Γ (j+1)) : ℕ) : ℝ) := by exact_mod_cast sum_ss Γ _
  have := AA_up h (j+1) (by omega) hj
  push_cast at h1 ⊢; linarith

/-- number of nodes -/
def cA (M : ℕ) (G O : ℕ → ℝ) : ℕ := Fintype.card (AT (Nd G M) (Nd O (M-1)))

lemma cA_le (h : Seqs M G O) : (cA M G O : ℝ) ≤ 10^14 * (M:ℝ)^2 := by
  have hM : (1:ℝ) ≤ M := by exact_mod_cast h.G_a.M1
  have h1 := (card_Nd (Γ := G) (L := M)).trans (sz_sum h.G_a)
  have h2 := (card_Nd (Γ := O) (L := M-1)).trans (sz_sum h.O_a)
  unfold cA; simp only [Fintype.card_sum, Fintype.card_fin] at *; push_cast at *
  nlinarith

/-- coefficients of `h` (even and odd index) -/
def hc (M : ℕ) (G O : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  if k + 1 < M then (∑ p ∈ range (M-(k+1)), tot G p (k+1)) + tot G 1 k + (∑ p ∈ range (M-1-(k+1)), tot O p (k+1)) + t * tot O 0 k else 0

lemma hc_nn (t : ℝ) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ hc M G O t k := by
  unfold hc; split_ifs
  · have := tot_nonneg (Γ := G) 1 k; have := tot_nonneg (Γ := O) 0 k
    have : 0 ≤ ∑ p ∈ range (M-(k+1)), tot G p (k+1) := sum_nonneg fun _ _ => tot_nonneg _ _
    have : 0 ≤ ∑ p ∈ range (M-1-(k+1)), tot O p (k+1) := sum_nonneg fun _ _ => tot_nonneg _ _
    positivity
  · exact le_rfl

lemma G_nn (h : Seqs M G O) (p : ℕ) (hp : p ≤ M) : 1 ≤ G p := Gpos h.G_a p hp

lemma tots (h : Seqs M G O) (k : ℕ) (hk : k + 1 < M) : tot G 1 k ≤ sz G (1+k) + 776 * (G (k+2) / G 1) ∧ tot O 0 k ≤ sz O k + 0.04 * G (k+2) := by
  have h1 := tot_le h.G_a 1 k (by omega)
  have h2 := tot_le h.O_a 0 k (by omega)
  rw [h.O_a.h0, div_one] at h2
  have h3 := h.X1 (k+1) (by omega)
  refine ⟨?_, ?_⟩
  · rw [show 1+1+k = k+2 by ring] at h1; exact h1
  · rw [show 0+1+k = k+1 by ring, show 0+k = k by ring] at h2
    rw [show k+1+1 = k+2 by ring] at h3; have := G_nn h (k+2) hk; linarith

lemma hc_le (h : Seqs M G O) (t : ℝ) (ht : 0 ≤ t) (ht3 : t ≤ 3) (k : ℕ) (hk : k + 1 < M) : hc M G O t k ≤ 10^14 * (M:ℝ)^2 + 4000 * G (k+2) := by
  have hG := G_nn h (k+2) hk
  have h1 := TT_le h.G_a k hk
  have h2 := tots h k hk
  have s1 := sz_le h.G_a (1+k) (by omega)
  have s2 := sz_le h.O_a k (by omega)
  have h3 : G (k+2) / G 1 ≤ G (k+2) := div_le_self (by linarith) (G_nn h 1 (by omega))
  have h4 : ∑ p ∈ range (M-1-(k+1)), tot O p (k+1) ≤ 10^13 * (M:ℝ)^2 + 1552 * G (k+2) := by
    rcases Nat.lt_or_ge (k+1) (M-1) with h5 | h5
    · have := TT_le h.O_a k h5; have := h.X2 (k+2) (by omega); linarith
    · rw [show M-1-(k+1) = 0 by omega]; simp; positivity
  have h5 : t * tot O 0 k ≤ 3 * tot O 0 k := mul_le_mul_of_nonneg_right ht3 (tot_nonneg _ _)
  unfold hc; rw [if_pos hk]
  have : 0 ≤ (M:ℝ)^2 := by positivity
  linarith [h2.1, h2.2]

/-- coefficients of `h` -/
def hh (M : ℕ) (G O : ℕ → ℝ) (j : ℕ) : ℝ := if j % 2 = 0 then hc M G O 3 (j/2) else hc M G O 2 (j/2)

lemma hh_nn (j : ℕ) : 0 ≤ hh M G O j := by unfold hh; split_ifs <;> exact hc_nn _ (by norm_num) _
lemma hh_zero (j : ℕ) (hj : 2*M ≤ j + 2) : hh M G O j = 0 := by
  unfold hh hc; split_ifs <;> first | rfl | omega
lemma hh_le (h : Seqs M G O) (j : ℕ) (hj : j + 2 < 2*M) : hh M G O j ≤ 10^14 * (M:ℝ)^2 + 4000 * G (j/2+2) := by
  unfold hh; split_ifs
  · exact hc_le h 3 (by norm_num) le_rfl _ (by omega)
  · exact hc_le h 2 (by norm_num) (by norm_num) _ (by omega)

/-- the digit-independent part of the equation -/
def ww (M : ℕ) (G O : ℕ → ℝ) (K' : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then K' - 1 + cA M G O else 0) + (if j = 1 then (cA M G O : ℝ) else 0) + hh M G O j + (if 1 ≤ j then hh M G O (j-1) else 0) + (if 2 ≤ j then hh M G O (j-2) else 0)

lemma ww_WB (h : Seqs M G O) (hM : 3 ≤ M) (K : ℕ) (hK : 10^17 * (M:ℝ)^2 ≤ K) :
    WB M G O (K + 2 * cA M G O + 1) (K + cA M G O + 1) (ww M G O (K + cA M G O + 1)) := by
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast h.G_a.M1
  have hA := cA_le h
  have hA0 : (0:ℝ) ≤ cA M G O := Nat.cast_nonneg _
  have hMM : (M:ℝ) ≤ (M:ℝ)^2 := by nlinarith
  have hGs : ∀ p, p + 1 < M → G (p+2) ≤ 50000 * M * G (p+1) := by
    intro p hp
    have := h.G_a.step (p+1) hp; have h5 := G_nn h (p+2) hp
    have h6 : (0:ℝ) ≤ ((p+1:ℕ):ℝ) := by positivity
    have e : p + 1 + 1 = p + 2 := by ring
    rw [e] at this; nlinarith
  have hG1 : G 1 ≤ 50000 * M := by
    have := h.G_a.step 0 (by omega); rw [h.G_a.h0] at this; simpa using this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · nlinarith
  · have h1 := hh_le h 0 (by omega)
    have h2 := hh_nn (M := M) (G := G) (O := O) 0
    have h3 := hGs 0 (by omega)
    simp only [zero_add, Nat.zero_div] at h1 h3
    have h4 : 50000 * (M:ℝ) * G 1 ≤ 50000 * M * (50000 * M) := by gcongr
    unfold ww; simp only [if_true]; norm_num
    rw [abs_le]; constructor <;> nlinarith
  · intro i hi
    have hX := Xs_big h i (by omega)
    have hX0 : 0 < Xs G O i := by linarith
    have hnn : 0 ≤ ww M G O (K + cA M G O + 1) (i+1) := by
      unfold ww; rw [if_neg (by omega)]
      have := hh_nn (M := M) (G := G) (O := O) (i+1); have := hh_nn (M := M) (G := G) (O := O) (i+1-1); have := hh_nn (M := M) (G := G) (O := O) (i+1-2)
      split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
    have target : ww M G O (K + cA M G O + 1) (i+1) ≤ 10^15 * (M:ℝ)^2 * Xs G O i := by
      -- each `hh` is at most `u * X`
      have m1 : (M:ℝ)^2 ≤ (M:ℝ)^2 * Xs G O i := le_mul_of_one_le_right (by positivity) (by linarith)
      have st : i + 2 < 2*M → Xs G O (i+1) ≤ 100000 * M * Xs G O i := Xs_step h i
      have bnd : ∀ j, j ≤ i+1 → i ≤ j + 1 → hh M G O j ≤ 2*10^14 * ((M:ℝ)^2 * Xs G O i) := by
        intro j h1 h2
        rcases Nat.lt_or_ge (j+2) (2*M) with h3 | h3
        · have h4 := hh_le h j h3
          have h5 : G (j/2+2) ≤ 5*10^9 * ((M:ℝ)^2 * Xs G O i) := by
            have t1 : (M:ℝ) * Xs G O i ≤ (M:ℝ)^2 * Xs G O i := by gcongr
            have t2 : Xs G O i ≤ (M:ℝ) * Xs G O i := le_mul_of_one_le_left hX0.le hM1
            rcases Nat.even_or_odd' i with ⟨p, hp | hp⟩
            · have hx : Xs G O i = G (p+1) := by rw [hp, Xs_even]
              have : j/2 = p ∨ j/2 + 1 = p := by omega
              rcases this with e | e
              · rw [e]; have := hGs p (by omega); rw [← hx] at this; linarith
              · rw [show j/2+2 = p+1 by omega, ← hx]; linarith
            · have h6 := st (by omega)
              have hx : Xs G O (i+1) = G (p+2) := by rw [hp, show 2*p+1+1 = 2*(p+1) by ring, Xs_even]
              rw [hx] at h6
              have : j/2 = p ∨ j/2 = p+1 := by omega
              rcases this with e | e
              · rw [e]; linarith
              · rw [e]; have h7 := hGs (p+1) (by omega)
                have h8 : 50000 * (M:ℝ) * G (p+1+1) ≤ 50000 * M * (100000 * M * Xs G O i) := by gcongr
                have h9 : 50000 * (M:ℝ) * (100000 * M * Xs G O i) = 5*10^9 * ((M:ℝ)^2 * Xs G O i) := by ring
                linarith
          linarith
        · rw [hh_zero j (by omega)]; positivity
      have b1 := bnd (i+1) le_rfl (by omega)
      have b2 := bnd i (by omega) (by omega)
      have P : 0 ≤ (M:ℝ)^2 * Xs G O i := by positivity
      unfold ww; rw [if_neg (by omega), if_pos (by omega : 1 ≤ i+1), Nat.add_sub_cancel]
      have c1 : (if i + 1 = 1 then (cA M G O : ℝ) else 0) ≤ 10^14 * ((M:ℝ)^2 * Xs G O i) := by split_ifs <;> linarith
      have c2 : (if 2 ≤ i + 1 then hh M G O (i+1-2) else 0) ≤ 2*10^14 * ((M:ℝ)^2 * Xs G O i) := by
        split_ifs with h2
        · exact bnd _ (by omega) (by omega)
        · positivity
      linarith
    have : 10^15 * (M:ℝ)^2 * Xs G O i ≤ 0.01 * (K + cA M G O + 1) * Xs G O i := by
      gcongr ?_ * _; linarith
    linarith

/-- the real target sequence has the right sums -/
lemma hsum (M : ℕ) (hM : 3 ≤ M) (G O : ℕ → ℝ) (K' : ℝ) (z : ℂ) :
    ∑ j ∈ range (2*M), (ww M G O K' j : ℂ) * z^j = K' - 1 + cA M G O + cA M G O * z + (1 + z + z^2) * ∑ j ∈ range (2*M-2), (hh M G O j : ℂ) * z^j := by
  have e : ∀ j, (ww M G O K' j : ℂ) * z^j = (if j = 0 then ((K':ℂ) - 1 + cA M G O) * z^j else 0) + (if j = 1 then (cA M G O : ℂ) * z^j else 0) + (hh M G O j : ℂ) * z^j + (if 1 ≤ j then (hh M G O (j-1) : ℂ) * z^j else 0) + (if 2 ≤ j then (hh M G O (j-2) : ℂ) * z^j else 0) := by
    intro j; unfold ww; split_ifs <;> push_cast <;> ring
  simp only [e, sum_add_distrib]
  obtain ⟨n, hn⟩ : ∃ n, 2*M = n + 2 := ⟨2*M-2, by omega⟩
  have z1 : hh M G O n = 0 := hh_zero n (by omega)
  have z2 : hh M G O (n+1) = 0 := hh_zero (n+1) (by omega)
  rw [hn, Nat.add_sub_cancel]
  rw [sum_eq_single 0 (by intro b _ hb; rw [if_neg hb]) (by intro h; simp at h), sum_eq_single 1 (by intro b _ hb; rw [if_neg hb]) (by intro h; simp at h)]
  have s1 : ∑ j ∈ range (n+2), (hh M G O j : ℂ) * z^j = ∑ j ∈ range n, (hh M G O j : ℂ) * z^j := by
    rw [sum_range_succ, sum_range_succ, z1, z2]; simp
  have s2 : ∑ j ∈ range (n+2), (if 1 ≤ j then (hh M G O (j-1) : ℂ) * z^j else 0) = z * ∑ j ∈ range n, (hh M G O j : ℂ) * z^j := by
    rw [sum_range_succ', sum_range_succ, mul_sum]
    simp [z1]; refine sum_congr rfl fun j _ => ?_; ring
  have s3 : ∑ j ∈ range (n+2), (if 2 ≤ j then (hh M G O (j-2) : ℂ) * z^j else 0) = z^2 * ∑ j ∈ range n, (hh M G O j : ℂ) * z^j := by
    rw [sum_range_succ', sum_range_succ', mul_sum]
    simp; refine sum_congr rfl fun j _ => ?_; ring
  rw [s1, s2, s3]; simp; ring
end
end CTLN
