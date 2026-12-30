import Ctln.Red2
open Matrix Finset
open scoped BigOperators
namespace CTLN
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Vtx (A : Type) (K : ℕ) := Unit ⊕ Fin K ⊕ A ⊕ A

/-- non-edge matrix: hub, clones, partners, nodes -/
def netN (S D : A → A → Prop) (H : A → Prop) [DecidableRel S] [DecidableRel D] [DecidablePred H] (K : ℕ) :
    Matrix (Vtx A K) (Vtx A K) ℝ
  | .inl _, .inr (.inr (.inr b)) => if H b then 1 else 0
  | .inr (.inl _), .inl _ => 1
  | .inr (.inr (.inl _)), .inl _ => 1
  | .inr (.inr (.inl a)), .inr (.inr (.inr b)) => if S a b then 1 else 0
  | .inr (.inr (.inr a)), .inr (.inr (.inl b)) => if a = b then 1 else 0
  | .inr (.inr (.inr a)), .inr (.inr (.inr b)) => if D a b then 1 else 0
  | _, _ => 0

variable (S D : A → A → Prop) (H : A → Prop) [DecidableRel S] [DecidableRel D] [DecidablePred H] (K : ℕ)

lemma netN_01 (i j) : netN S D H K i j = 0 ∨ netN S D H K i j = 1 := by
  rcases i with i | i | i | i <;> rcases j with j | j | j | j <;> simp only [netN] <;> (try split_ifs) <;> simp

lemma exists_rec (rk : A → ℕ) (hS : ∀ a b, S a b → rk b < rk a) (hD : ∀ a b, D a b → rk b < rk a) (c : ℝ) :
    ∃ g : A → ℝ, ∀ a, g a = 1 + c^2 * (∑ b, if S a b then g b else 0) - c * ∑ b, if D a b then g b else 0 := by
  have : ∀ n : ℕ, ∃ g : A → ℝ, ∀ a, rk a < n → g a = 1 + c^2 * (∑ b, if S a b then g b else 0) - c * ∑ b, if D a b then g b else 0 := by
    intro n
    induction n with
    | zero => exact ⟨0, fun a h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      refine ⟨fun a => if rk a < n then g a else 1 + c^2 * (∑ b, if S a b then g b else 0) - c * ∑ b, if D a b then g b else 0, ?_⟩
      intro a ha
      have hle : rk a ≤ n := Nat.lt_succ_iff.mp ha
      have e1 : (∑ b, if S a b then (if rk b < n then g b else 1 + c^2 * (∑ b', if S b b' then g b' else 0) - c * ∑ b', if D b b' then g b' else 0) else 0) = ∑ b, if S a b then g b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : S a b
        · have : rk b < n := (hS a b h).trans_le hle
          simp [h, this]
        · simp [h]
      have e2 : (∑ b, if D a b then (if rk b < n then g b else 1 + c^2 * (∑ b', if S b b' then g b' else 0) - c * ∑ b', if D b b' then g b' else 0) else 0) = ∑ b, if D a b then g b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : D a b
        · have : rk b < n := (hD a b h).trans_le hle
          simp [h, this]
        · simp [h]
      rw [e1, e2]
      by_cases h : rk a < n
      · simp only [h, if_pos]; exact hg a h
      · simp only [h, if_false]
  obtain ⟨g, hg⟩ := this (Finset.univ.sup rk + 1)
  exact ⟨g, fun a => hg a (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a)))⟩

theorem net_pos (rk : A → ℕ) (hS : ∀ a b, S a b → rk b < rk a) (hD : ∀ a b, D a b → rk b < rk a)
    (hDS : ∀ a b, D a b → S a b) (hH : ∃ a, H a)
    (hcov : ∀ a, (∃ g, H g ∧ ∀ b, S a b → S g b) ∨ ∃ g, S g a) (c : ℝ) (hc : 2 < c) :
    ∃ v : Vtx A K → ℝ, (∀ i, 0 < v i) ∧ ∀ i, v i + c * (netN S D H K *ᵥ v) i = 1 := by
  obtain ⟨g, hg⟩ := exists_rec S D rk hS hD c
  set gS : A → ℝ := fun a => ∑ b, if S a b then g b else 0 with hgS
  set gD : A → ℝ := fun a => ∑ b, if D a b then g b else 0 with hgD
  have g1 : ∀ n a, rk a < n → 1 ≤ g a := by
    intro n
    induction n with
    | zero => exact fun a h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro a ha
      have hle : rk a ≤ n := Nat.lt_succ_iff.mp ha
      have hpos : ∀ b, S a b → 1 ≤ g b := fun b h => ih b ((hS a b h).trans_le hle)
      have h1 : 0 ≤ gS a := Finset.sum_nonneg fun b _ => by
        split_ifs with h
        · linarith [hpos b h]
        · exact le_rfl
      have h2 : gD a ≤ gS a := Finset.sum_le_sum fun b _ => by
        by_cases h : D a b
        · simp [h, hDS a b h]
        · by_cases h' : S a b
          · simp [h, h']; linarith [hpos b h']
          · simp [h, h']
      rw [hg a]; change 1 ≤ 1 + c^2 * gS a - c * gD a
      nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by linarith), mul_nonneg h1 (show 0 ≤ c^2 - c by nlinarith)]
  have g1' : ∀ a, 1 ≤ g a := fun a => g1 (rk a + 1) a (Nat.lt_succ_self _)
  have hSn : ∀ a, 0 ≤ gS a := fun a => Finset.sum_nonneg fun b _ => by split_ifs <;> [linarith [g1' b]; exact le_rfl]
  have hDSle : ∀ a, gD a ≤ gS a := fun a => Finset.sum_le_sum fun b _ => by
    by_cases h : D a b
    · simp [h, hDS a b h]
    · by_cases h' : S a b
      · simp [h, h']; linarith [g1' b]
      · simp [h, h']
  set gH : ℝ := ∑ a, if H a then g a else 0
  have hgH : ∀ a, H a → g a ≤ gH := by
    intro a ha
    have := Finset.single_le_sum (f := fun a => if H a then g a else 0) (fun b _ => by split_ifs <;> [linarith [g1' b]; exact le_rfl]) (Finset.mem_univ a)
    simpa [ha] using this
  have hgH1 : 1 ≤ gH := by obtain ⟨a, ha⟩ := hH; exact (g1' a).trans (hgH a ha)
  let gh : A → ℝ := fun a => 1 + c^2 * gS a
  have hgh : ∀ a, gh a ≤ 2 * g a := by
    intro a; simp only [gh]; rw [hg a]; change 1 + c^2 * gS a ≤ 2 * (1 + c^2 * gS a - c * gD a)
    nlinarith [mul_le_mul_of_nonneg_left (hDSle a) (show 0 ≤ c by linarith), mul_nonneg (hSn a) (show 0 ≤ c^2 - 2*c by nlinarith)]
  have hmain : ∀ n a, Finset.univ.sup rk - rk a < n → gh a ≤ 2 * gH := by
    intro n
    induction n with
    | zero => exact fun a h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro a ha
      rcases hcov a with ⟨γ, hγ, hsub⟩ | ⟨γ, hγ⟩
      · have h1 : gS a ≤ gS γ := Finset.sum_le_sum fun b _ => by
          by_cases h : S a b
          · simp [h, hsub b h]
          · simp only [h, if_false]; split_ifs <;> [linarith [g1' b]; exact le_rfl]
        have h2 : gh a ≤ gh γ := by simp only [gh]; nlinarith
        linarith [hgh γ, hgH γ hγ]
      · have hr := hS γ a hγ
        have hr2 : rk γ ≤ Finset.univ.sup rk := Finset.le_sup (Finset.mem_univ γ)
        have h1 := ih γ (by omega)
        have h2 : g a ≤ gS γ := by
          have := Finset.single_le_sum (f := fun b => if S γ b then g b else 0) (fun b _ => by split_ifs <;> [linarith [g1' b]; exact le_rfl]) (Finset.mem_univ a)
          simpa [hγ] using this
        have h3 := hgh a
        have h4 := g1' a
        simp only [gh] at h1 h3 ⊢
        have h5 : 2 * gS γ ≤ c^2 * gS γ := mul_le_mul_of_nonneg_right (by nlinarith) (hSn γ)
        linarith
  have hgh2 : ∀ a, gh a ≤ 2 * gH := fun a => hmain _ a (Nat.lt_succ_self _)
  set x := (1 - 1/c + 1/c^2) / (c * gH + 1/c^2) with hx
  have hc0 : 0 < c := by linarith
  have hnum : 0 < 1 - 1/c + 1/c^2 := by
    have : 1/c < 1 := by rw [div_lt_one hc0]; linarith
    have : 0 < 1/c^2 := by positivity
    linarith
  have hnum1 : 1 - 1/c + 1/c^2 ≤ 1 := by
    have : 1/c^2 ≤ 1/c := by
      apply one_div_le_one_div_of_le hc0; nlinarith
    linarith
  have hden : 0 < c * gH + 1/c^2 := by positivity
  have hx0 : 0 < x := div_pos hnum hden
  have hxe : x * (c * gH + 1/c^2) = 1 - 1/c + 1/c^2 := by rw [hx]; field_simp
  have hxc : x * (c * gH) < 1 := by
    have : 0 < x * (1/c^2) := by positivity
    nlinarith
  have hxg : ∀ a, x * gh a < 1 := by
    intro a
    have : gh a ≤ c * gH := (hgh2 a).trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hx0.le]
  have hx1 : x < 1 := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ c * gH by nlinarith) hx0.le]
  set a0 := (1-x)/c with ha0
  have ha0p : 0 < a0 := div_pos (by linarith) hc0
  have ha01 : a0 < 1 := by rw [ha0, div_lt_one hc0]; linarith
  refine ⟨fun i => match i with
    | .inl _ => (1-a0)/c
    | .inr (.inl _) => a0
    | .inr (.inr (.inl a)) => (1 - x * gh a)/c
    | .inr (.inr (.inr a)) => x * g a, ?_, ?_⟩
  · rintro (i | i | i | i)
    · exact div_pos (by linarith) hc0
    · exact ha0p
    · exact div_pos (by linarith [hxg i]) hc0
    · exact mul_pos hx0 (by linarith [g1' i])
  · have key : ∀ (T : A → Prop) [DecidablePred T], (∑ b, (if T b then (1:ℝ) else 0) * (x * g b)) = x * ∑ b, if T b then g b else 0 := by
      intro T _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> ring
    rintro (i | i | i | i)
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, netN]
      rw [key]
      simp only [zero_mul, Finset.sum_const_zero, zero_add]
      change (1-a0)/c + c * (x * gH) = 1
      have : (1-a0)/c = 1/c - 1/c^2 + x/c^2 := by rw [ha0]; field_simp; ring
      rw [this]; have := hxe; ring_nf at this ⊢; linarith
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, netN]
      simp; field_simp; ring
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, netN]
      rw [key]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, Finset.univ_unique, Finset.sum_singleton, one_mul]
      change (1 - x * gh i)/c + c * ((1-a0)/c + x * gS i) = 1
      simp only [gh, ha0]; field_simp; ring
    · simp only [mulVec, dotProduct, Fintype.sum_sum_type, netN]
      rw [key]
      simp only [zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      change x * g i + c * ((1 - x * gh i)/c + x * gD i) = 1
      have : g i = gh i - c * gD i := by simp only [gh]; rw [hg i]
      rw [this]; field_simp; ring

/-- the scalar function whose zeros are the bad eigenvalues -/
noncomputable def Feq (K : ℕ) (nA : ℕ) (l Φ Ξ : ℂ) : ℂ :=
  ((K:ℂ) + nA + 1 + l) * (l + 1 + l * Φ) - (l^2+l+1) + (l^2+l+1) * Ξ

theorem net_noBad (rk : A → ℕ) (hS : ∀ a b, S a b → rk b < rk a) (hD : ∀ a b, D a b → rk b < rk a)
    (c : ℝ) (hc : 0 < c)
    (h : ∀ l : ℂ, l.re ≤ -1/c → ∃ k h : A → ℂ,
      (∀ b, k b = (if H b then 1 else 0) + ∑ a, ((if S a b then (l^2)⁻¹ else 0) + (if D a b then l⁻¹ else 0)) * k a) ∧
      (∀ b, h b = (l + ∑ a, if S a b then 1 else 0) + ∑ a, ((if S a b then (l^2)⁻¹ else 0) + (if D a b then l⁻¹ else 0)) * h a) ∧
      Feq K (Fintype.card A) l ((l^2)⁻¹ * ∑ b, k b) ((l^2)⁻¹ * ∑ b, h b) ≠ 0) :
    NoBad (netN S D H K) c := by
  intro l u μ hl hu hN hsum
  obtain ⟨k, hh, hk, hhh, hF⟩ := h l hl
  have hl0 : l ≠ 0 := by
    intro h0; rw [h0] at hl; simp at hl
    have : -1/c < 0 := div_neg_of_neg_of_pos (by norm_num) hc
    linarith
  set uh := u (.inl ())
  set a : A → ℂ := fun x => u (.inr (.inr (.inr x)))
  set p : A → ℂ := fun x => u (.inr (.inr (.inl x)))
  set q : Fin K → ℂ := fun x => u (.inr (.inl x))
  have cast_ite : ∀ (P : Prop) [Decidable P], (((if P then (1:ℝ) else 0) : ℝ) : ℂ) = if P then 1 else 0 := by
    intro P _; split_ifs <;> simp
  have r1 : ∑ b, (if H b then a b else 0) = l * uh + μ := by
    have := hN (.inl ())
    simpa only [Fintype.sum_sum_type, netN, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, zero_add, cast_ite, ite_mul, one_mul] using this
  have r2 : ∀ i, uh = l * q i + μ := by
    intro i
    have := hN (.inr (.inl i))
    simpa [Fintype.sum_sum_type, netN] using this
  have r3 : ∀ x, uh + ∑ b, (if S x b then a b else 0) = l * p x + μ := by
    intro x
    have := hN (.inr (.inr (.inl x)))
    simpa only [Fintype.sum_sum_type, netN, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_mul, Finset.sum_const_zero, zero_add, cast_ite, ite_mul, Finset.univ_unique, Finset.sum_singleton] using this
  have r4 : ∀ x, p x + ∑ b, (if D x b then a b else 0) = l * a x + μ := by
    intro x
    have := hN (.inr (.inr (.inr x)))
    simpa only [Fintype.sum_sum_type, netN, Complex.ofReal_zero, one_mul, zero_mul, Finset.sum_const_zero, zero_add, cast_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] using this
  have r5 : uh + (∑ i, q i + (∑ x, p x + ∑ x, a x)) = 0 := by
    have := hsum
    simpa only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] using this
  set κ := uh - μ - l * μ with hκ
  have ra : ∀ x, a x = (l^2)⁻¹ * κ + ∑ b, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * a b := by
    intro x
    have e : ∑ b, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * a b
        = (l^2)⁻¹ * (∑ b, if S x b then a b else 0) + l⁻¹ * ∑ b, if D x b then a b else 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e]
    have h3 := r3 x; have h4 := r4 x
    field_simp
    rw [hκ]
    linear_combination (-1:ℂ) * h3 - l * h4
  have adj : ∀ (w c0 : A → ℂ), (∀ b, w b = c0 b + ∑ x, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * w x) →
      ∑ b, c0 b * a b = (l^2)⁻¹ * κ * ∑ b, w b := by
    intro w c0 hw
    have e1 : ∑ b, w b * a b = ∑ b, c0 b * a b + ∑ b, (∑ x, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * w x) * a b := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      conv_lhs => rw [hw b]
      ring
    have e2 : ∑ x, w x * a x = (l^2)⁻¹ * κ * ∑ b, w b + ∑ x, w x * ∑ b, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * a b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
      conv_lhs => rw [ra b]
      ring
    have e3 : ∑ b, (∑ x, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * w x) * a b
        = ∑ x, w x * ∑ b, ((if S x b then (l^2)⁻¹ else 0) + (if D x b then l⁻¹ else 0)) * a b := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
    rw [e3] at e1
    linear_combination e2 - e1
  have s1 : l * uh + μ = (l^2)⁻¹ * κ * ∑ b, k b := by
    rw [← adj k _ hk, ← r1]; exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have s2 : ∑ x, ∑ b, (if S x b then a b else 0) + l * ∑ x, a x = (l^2)⁻¹ * κ * ∑ b, hh b := by
    rw [← adj hh _ hhh, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [add_mul, Finset.sum_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have s3 : l * ∑ i, q i = K * (uh - μ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => show l * q i = uh - μ by rw [r2 i]; ring]; simp; ring
  have s4 : l * ∑ x, p x = (Fintype.card A : ℂ) * (uh - μ) + ∑ x, ∑ b, (if S x b then a b else 0) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun x _ => show l * p x = (uh - μ) + ∑ b, (if S x b then a b else 0) by linear_combination -(r3 x)]
    rw [Finset.sum_add_distrib]; simp; ring
  set Φ := (l^2)⁻¹ * ∑ b, k b with hΦ
  set Ξ := (l^2)⁻¹ * ∑ b, hh b with hΞ
  have R : μ * (l^2+l+1) = κ * (Φ - l) := by
    have : l * uh + μ = κ * Φ := by rw [s1, hΦ]; ring
    rw [hκ] at this ⊢; linear_combination this
  have T : l * uh + (K + Fintype.card A : ℂ) * (uh - μ) + κ * Ξ = 0 := by
    have : ∑ x, ∑ b, (if S x b then a b else 0) + l * ∑ x, a x = κ * Ξ := by rw [s2, hΞ]; ring
    linear_combination l * r5 - s3 - s4 - this
  by_cases hκ0 : κ = 0
  · have huh : uh = μ + l * μ := by have := hκ0; rw [hκ] at this; linear_combination this
    have hμE : μ * (l^2+l+1) = 0 := by rw [R, hκ0]; ring
    rcases mul_eq_zero.mp hμE with h0 | h0
    · -- u = 0
      have huh0 : uh = 0 := by rw [huh, h0]; ring
      have ha : ∀ n x, rk x < n → a x = 0 := by
        intro n
        induction n with
        | zero => exact fun x h => absurd h (Nat.not_lt_zero _)
        | succ n ih =>
          intro x hx
          rw [ra x, hκ0, mul_zero, zero_add]
          refine Finset.sum_eq_zero fun b _ => ?_
          by_cases h1 : S x b
          · rw [ih b (by have := hS x b h1; omega), mul_zero]
          · by_cases h2 : D x b
            · rw [ih b (by have := hD x b h2; omega), mul_zero]
            · simp [h1, h2]
      have ha' : ∀ x, a x = 0 := fun x => ha _ x (Nat.lt_succ_self _)
      apply hu
      ext i
      rcases i with i | i | i | i
      · exact huh0
      · have := r2 i; rw [huh0, h0] at this
        have h3 : l * q i = 0 := by linear_combination -this
        exact (mul_eq_zero.mp h3).resolve_left hl0
      · have := r3 i; simp only [ha', ite_self, Finset.sum_const_zero] at this; rw [huh0, h0] at this
        have h3 : l * p i = 0 := by linear_combination -this
        exact (mul_eq_zero.mp h3).resolve_left hl0
      · exact ha' i
    · by_cases hμ0 : μ = 0
      · -- same as before; reduce
        have huh0 : uh = 0 := by rw [huh, hμ0]; ring
        have ha : ∀ n x, rk x < n → a x = 0 := by
          intro n
          induction n with
          | zero => exact fun x h => absurd h (Nat.not_lt_zero _)
          | succ n ih =>
            intro x hx
            rw [ra x, hκ0, mul_zero, zero_add]
            refine Finset.sum_eq_zero fun b _ => ?_
            by_cases h1 : S x b
            · rw [ih b (by have := hS x b h1; omega), mul_zero]
            · by_cases h2 : D x b
              · rw [ih b (by have := hD x b h2; omega), mul_zero]
              · simp [h1, h2]
        have ha' : ∀ x, a x = 0 := fun x => ha _ x (Nat.lt_succ_self _)
        apply hu
        ext i
        rcases i with i | i | i | i
        · exact huh0
        · have := r2 i; rw [huh0, hμ0] at this
          have h3 : l * q i = 0 := by linear_combination -this
          exact (mul_eq_zero.mp h3).resolve_left hl0
        · have := r3 i; simp only [ha', ite_self, Finset.sum_const_zero] at this; rw [huh0, hμ0] at this
          have h3 : l * p i = 0 := by linear_combination -this
          exact (mul_eq_zero.mp h3).resolve_left hl0
        · exact ha' i
      · rw [hκ0, huh] at T
        have h3 : μ * l * (l + 1 + (K + Fintype.card A : ℂ)) = 0 := by linear_combination T
        have h4 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hμ0 hl0)
        set n : ℝ := K + Fintype.card A + 1
        have hn : 1 ≤ n := by have : (0:ℝ) ≤ (K:ℝ) + Fintype.card A := by positivity
                              simp only [n]; linarith
        have h5 : l = ((-n : ℝ) : ℂ) := by simp only [n]; push_cast; linear_combination h4
        rw [h5] at h0
        have h6 : (-n)^2 + (-n) + 1 = 0 := by exact_mod_cast h0
        nlinarith
  · apply hF
    have : κ * Feq K (Fintype.card A) l Φ Ξ = 0 := by
      have huh : uh = κ + μ + l * μ := by rw [hκ]; ring
      rw [huh] at T
      simp only [Feq]
      linear_combination (l^2+l+1) * T - (l*(1+l) + (K + Fintype.card A : ℂ)*l) * R
    exact (mul_eq_zero.mp this).resolve_left hκ0
end CTLN
