import Ctln.Poly
import Ctln.Levels
open Polynomial Finset
open scoped BigOperators
namespace CTLN
noncomputable section

lemma E_one_le (L : List ℝ) (B : ℝ) (h : ∀ x ∈ L, x ≤ B) : E L 1 ≤ B * L.length := by
  induction L with
  | nil => simp [E]
  | cons x L ih =>
    rw [E_cons, E_zero]; have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    simp only [List.length_cons]; push_cast; linarith

lemma E_sq (L : List ℝ) (h : ∀ x ∈ L, 10000 ≤ x) : ∀ n, 2 ≤ n → n ≤ L.length → (L.length:ℝ)^2 ≤ E L n := by
  induction L with
  | nil => intro n h1 h2; simp at h2; omega
  | cons x L ih =>
    intro n h1 h2
    have hL := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have hnn := E_nonneg L (fun y hy => by have := hL y hy; linarith)
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    simp only [List.length_cons] at h2 ⊢
    have h3 := E_low 10000 (by norm_num) L hL n (by omega) (by omega)
    have h4 : 10000 * (10000 * (L.length:ℝ)) ≤ x * E L n := mul_le_mul hx h3 (by positivity) (by linarith)
    have hl : (1:ℝ) ≤ L.length := by exact_mod_cast (show 1 ≤ L.length by omega)
    rw [E_cons]; push_cast
    rcases Nat.lt_or_ge n L.length with h5 | h5
    · have := ih hL (n+1) (by omega) (by omega); nlinarith
    · rcases Nat.lt_or_ge n 2 with h6 | h6
      · have : L.length = 1 := by omega
        rw [this] at h4 ⊢; have := hnn (n+1); push_cast at *; linarith
      · have := ih hL n h6 (by omega)
        have h7 : 10000 * (L.length:ℝ)^2 ≤ x * E L n := mul_le_mul hx this (by positivity) (by linarith)
        have := hnn (n+1); nlinarith

lemma E_cu (L : List ℝ) (h : ∀ x ∈ L, 10000 ≤ x) : ∀ n, 3 ≤ n → n ≤ L.length → (L.length:ℝ)^3 ≤ E L n := by
  induction L with
  | nil => intro n h1 h2; simp at h2; omega
  | cons x L ih =>
    intro n h1 h2
    have hL := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have hnn := E_nonneg L (fun y hy => by have := hL y hy; linarith)
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    simp only [List.length_cons] at h2 ⊢
    have h3 := E_sq L hL n (by omega) (by omega)
    have h4 : 10000 * ((L.length:ℝ)^2) ≤ x * E L n := mul_le_mul hx h3 (by positivity) (by linarith)
    have hl : (1:ℝ) ≤ L.length := by exact_mod_cast (show 1 ≤ L.length by omega)
    have hl2 : (L.length:ℝ) ≤ (L.length:ℝ)^2 := by nlinarith
    rw [E_cons]; push_cast
    have e : ((L.length:ℝ)+1)^3 = (L.length:ℝ)^3 + 3 * (L.length:ℝ)^2 + 3 * L.length + 1 := by ring
    rw [e]
    rcases Nat.lt_or_ge n L.length with h5 | h5
    · have := ih hL (n+1) (by omega) (by omega); linarith
    · rcases Nat.lt_or_ge n 3 with h6 | h6
      · have : L.length = 2 := by omega
        rw [this] at h4 ⊢; have := hnn (n+1); push_cast at *; linarith
      · have := ih hL n h6 (by omega)
        have h7 : 10000 * (L.length:ℝ)^3 ≤ x * E L n := mul_le_mul hx this (by positivity) (by linarith)
        have h8 : (L.length:ℝ)^2 ≤ (L.length:ℝ)^3 := by nlinarith [sq_nonneg (L.length:ℝ)]
        have := hnn (n+1); linarith

lemma E_qc (L : List ℝ) (h : ∀ x ∈ L, 10000 ≤ x) : ∀ n p i l, l - p ≤ n → p ≤ i → i ≤ l → l ≤ L.length → min (E L p) (E L l) ≤ E L i := by
  have hpos : ∀ x ∈ L, 0 ≤ x := fun x hx => by linarith [h x hx]
  have hnn := E_nonneg L hpos
  intro n
  induction n with
  | zero => intro p i l h1 h2 h3 _; have : i = l := by omega
            subst this; exact min_le_right _ _
  | succ n ih =>
    intro p i l h1 h2 h3 h4
    rcases Nat.eq_or_lt_of_le h2 with h5 | h5
    · subst h5; exact min_le_left _ _
    rcases Nat.eq_or_lt_of_le h3 with h6 | h6
    · subst h6; exact min_le_right _ _
    obtain ⟨b, rfl⟩ : ∃ b, l = b + 2 := ⟨l-2, by omega⟩
    have h7 := E_lc L hpos p b (by omega)
    set m := min (E L p) (E L (b+2)) with hm
    have hm0 : 0 ≤ m := le_min (hnn _) (hnn _)
    have m1 : m ≤ E L p := min_le_left _ _
    have m2 : m ≤ E L (b+2) := min_le_right _ _
    rcases le_or_gt m (E L (p+1)) with h8 | h8
    · exact (le_min h8 m2).trans (ih (p+1) i (b+2) (by omega) (by omega) h3 h4)
    rcases le_or_gt m (E L (b+1)) with h9 | h9
    · exact (le_min m1 h9).trans (ih p i (b+1) (by omega) h2 (by omega) (by omega))
    exfalso
    have a1 : m * m ≤ E L p * E L (b+2) := mul_le_mul m1 m2 hm0 (hnn _)
    have a2 : E L (p+1) * E L (b+1) < m * m := by
      have := hnn (p+1); have := hnn (b+1)
      nlinarith
    linarith

theorem adm_list (L : List ℝ) (M : ℕ) (h : ∀ x ∈ L, 10000 ≤ x ∧ x ≤ 5*10000) (hL : L.length ≤ M) (hM : 1 ≤ M) : Adm M L.length (E L) := by
  have hpos : ∀ x ∈ L, 0 ≤ x := fun x hx => by linarith [(h x hx).1]
  have hnn := E_nonneg L hpos
  have h1 : E L 1 ≤ 50000 * M := by
    refine (E_one_le L 50000 fun x hx => by linarith [(h x hx).2]).trans ?_
    have : (L.length:ℝ) ≤ M := by exact_mod_cast hL
    linarith
  refine ⟨hL, hM, E_zero L, ?_, ?_, fun a b => E_mul L hpos a b, fun p i l a b c => E_qc L (fun x hx => (h x hx).1) (l-p) p i l le_rfl a b c, ?_⟩
  · intro l h2 h3
    have := E_low 10000 (by norm_num) L (fun x hx => (h x hx).1) l h2 h3
    have hl : (1:ℝ) ≤ L.length := by exact_mod_cast (show 1 ≤ L.length by omega)
    linarith
  · intro l _
    have h3 := E_mul L hpos 1 l
    have h2 : ((1+l).choose 1 : ℝ) = l+1 := by rw [Nat.choose_one_right]; push_cast; ring
    rw [h2, show 1+l = l+1 by ring] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right h1 (hnn l))
  · intro l; exact (E_fact L hpos l).trans (pow_le_pow_left₀ (hnn 1) h1 l)

/-- the two coefficient sequences together with everything used about them -/
structure Seqs (M : ℕ) (G O : ℕ → ℝ) : Prop where
  G_c : ∀ p, p ≤ M → G p = (Q 10000 M).coeff (M - p)
  O_c : ∀ p, p ≤ M-1 → O p = (Q 10000 (M-1)).coeff (M-1-p)
  G_a : Adm M M G
  O_a : Adm M (M-1) O
  O_nn : ∀ p, 0 ≤ O p
  X1 : ∀ p, p ≤ M-1 → 20000 * O p ≤ G (p+1)
  X2 : ∀ p, p ≤ M-1 → O p ≤ G p
  X3 : ∀ p, p + 1 ≤ M → G (p+1) ≤ O (p+1) + 30000 * O p
  G2 : ∀ p, 2 ≤ p → p ≤ M → (M:ℝ)^2 ≤ G p
  G3 : ∀ p, 3 ≤ p → p ≤ M → (M:ℝ)^3 ≤ G p

theorem exists_seqs (M : ℕ) (hM : 3 ≤ M) : ∃ G O : ℕ → ℝ, Seqs M G O := by
  obtain ⟨LG, g1, g2, g3⟩ := Q_split 10000 (by norm_num) M
  obtain ⟨LO, o1, o2, o3⟩ := Q_split 10000 (by norm_num) (M-1)
  have gc : ∀ p, p ≤ M → E LG p = (Q 10000 M).coeff (M - p) := by
    intro p hp; have := prod_coeff LG p (by omega); rw [g1] at this; rw [g3]; exact this.symm
  have oc : ∀ p, p ≤ M-1 → E LO p = (Q 10000 (M-1)).coeff (M-1-p) := by
    intro p hp; have := prod_coeff LO p (by omega); rw [o1] at this; rw [o3]; exact this.symm
  have onn := E_nonneg LO (fun x hx => by linarith [(o2 x hx).1])
  have gnn := E_nonneg LG (fun x hx => by linarith [(g2 x hx).1])
  have gl := fun x hx => (g2 x hx).1
  have rcc : ∀ p, p + 1 ≤ M → ∃ u, 0 ≤ u ∧ u ≤ 5000 * E LO p ∧ E LG (p+1) = E LO (p+1) + 30000 * E LO p - u := by
    intro p hp
    obtain ⟨k, rfl⟩ : ∃ k, M = k+3 := ⟨M-3, by omega⟩
    have e : Q 10000 (k+3) = (X + C (3*10000)) * Q 10000 (k+2) - C (10000^2) * Q 10000 (k+1) := rfl
    have hg := Q_grow 10000 (by norm_num) (k+1) (k+2-p)
    have h1 : E LO p = (Q 10000 (k+2)).coeff (k+2-p) := oc p (by omega)
    have h2 : ((X : ℝ[X]) * Q 10000 (k+2)).coeff (k+2-p) = E LO (p+1) := by
      rcases Nat.lt_or_ge p (k+2) with h | h
      · rw [show k+2-p = (k+2-(p+1))+1 by omega, coeff_X_mul]; exact (oc (p+1) (by omega)).symm
      · rw [show k+2-p = 0 by omega, E_big LO (p+1) (by omega)]; simp
    refine ⟨10000^2 * (Q 10000 (k+1)).coeff (k+2-p), mul_nonneg (by norm_num) hg.1, ?_, ?_⟩
    · rw [h1]; have := hg.2; linarith
    · rw [gc (p+1) hp, show k+3-(p+1) = k+2-p by omega, e, coeff_sub, coeff_C_mul, add_mul, coeff_add, coeff_C_mul, h2, h1]; ring
  refine ⟨E LG, E LO, gc, oc, ?_, ?_, onn, ?_, ?_, ?_, ?_, ?_⟩
  · have := adm_list LG M g2 (by omega) (by omega); rwa [g1] at this
  · have := adm_list LO M o2 (by omega) (by omega); rwa [o1] at this
  · intro p hp
    rw [oc p hp, gc (p+1) (by omega)]
    have := (Q_grow 10000 (by norm_num) (M-1) (M-1-p)).2
    rw [show M-1+1 = M by omega] at this
    rw [show M-(p+1) = M-1-p by omega]; linarith
  · intro p hp
    rcases p with _ | p
    · rw [E_zero, E_zero]
    · obtain ⟨u, _, h2, h3⟩ := rcc p (by omega); have := onn p; linarith
  · intro p hp; obtain ⟨u, h1, _, h3⟩ := rcc p hp; linarith
  · intro p h1 h2; have := E_sq LG gl p h1 (by omega); rwa [g1] at this
  · intro p h1 h2; have := E_cu LG gl p h1 (by omega); rwa [g1] at this
end
end CTLN
