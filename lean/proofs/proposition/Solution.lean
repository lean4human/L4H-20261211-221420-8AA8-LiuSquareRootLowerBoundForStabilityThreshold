import Target
import Ctln.Final

open CTLN

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro hasWitness threshold
  refine ⟨1/10^12, by norm_num, 2*10^17 * (10^16+1)^2, fun n hn => ?_⟩
  set D := 2*10^17 with hD
  set M := Nat.sqrt (n / D) with hMdef
  have hDpos : 0 < D := by norm_num [hD]
  have h1 : M^2 ≤ n / D := Nat.sqrt_le' _
  have h2 : n / D < (M+1)^2 := Nat.lt_succ_sqrt' _
  have h3 : D * M^2 ≤ n := (Nat.mul_le_mul_left D h1).trans (Nat.mul_div_le n D)
  have h4 : n < D * (M+1)^2 := by
    rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hDpos).mp h2
  have hM : 10^16 ≤ M := by
    rw [hMdef, Nat.le_sqrt', Nat.le_div_iff_mul_le hDpos]
    refine le_trans ?_ hn; norm_num [hD]
  have hMr : (10^16:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨N, h01, hd, hne, ε, δ, he, he1, hδ, hleg, hq, hx, hst, hdet⟩ := exists_good M n hM h3
  have hw : hasWitness n ((M:ℝ)/100 - 1) := by
    refine ⟨by linarith, N, h01, hd, hne, ε, δ, he, he1, hδ, hleg, hq, hx, hst, hdet⟩
  have hbdd : BddAbove {q | hasWitness n q} := by
    refine ⟨2 * (n:ℝ)^2, ?_⟩
    rintro q ⟨_, N, h01, hd, hne, ε, δ, he, he1, hδ, _, hq, _, hst, _⟩
    have := ratio_le N h01 hd hne ε δ he he1 hδ hst
    rw [Fintype.card_fin, hq] at this; exact this
  have hthr : (M:ℝ)/100 - 1 ≤ threshold n := by
    have hne' : ({q | hasWitness n q} : Set ℝ).Nonempty := ⟨_, hw⟩
    show _ ≤ @ite ℝ _ (Classical.propDecidable _) _ _
    rw [ite_eq_left hne']; exact le_csSup hbdd hw
  have h5 : Real.sqrt n ≤ 5*10^8 * (M+1) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (n:ℝ) ≤ 2*10^17 * ((M:ℝ)+1)^2 := by
      have := h4.le; rw [hD] at this; exact_mod_cast this
    have : 0 ≤ ((M:ℝ)+1)^2 := by positivity
    linarith
  linarith
