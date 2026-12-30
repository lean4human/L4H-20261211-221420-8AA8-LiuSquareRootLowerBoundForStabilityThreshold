import Mathlib
open Polynomial Finset
open scoped BigOperators
namespace CTLN

/-- elementary symmetric functions of a list -/
def E : List ℝ → ℕ → ℝ
  | [], 0 => 1
  | [], (_+1) => 0
  | (_::_), 0 => 1
  | (x::L), (n+1) => E L (n+1) + x * E L n

lemma E_zero (L : List ℝ) : E L 0 = 1 := by cases L <;> rfl
lemma E_cons (x : ℝ) (L : List ℝ) (n : ℕ) : E (x::L) (n+1) = E L (n+1) + x * E L n := rfl

lemma E_nonneg (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) : ∀ n, 0 ≤ E L n := by
  induction L with
  | nil => intro n; cases n <;> simp [E]
  | cons x L ih =>
    intro n
    have hL := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases n with
    | zero => simp [E]
    | succ n => rw [E_cons]; have := h x List.mem_cons_self; have := hL n; have := hL (n+1); positivity

lemma E_big (L : List ℝ) : ∀ n, L.length < n → E L n = 0 := by
  induction L with
  | nil => intro n h; cases n with | zero => simp at h | succ n => rfl
  | cons x L ih =>
    intro n h; cases n with
    | zero => simp at h
    | succ n => rw [E_cons, ih _ (by simp at h; omega), ih _ (by simp at h; omega)]; ring

lemma E_low (r : ℝ) (hr : 2 ≤ r) (L : List ℝ) (h : ∀ x ∈ L, r ≤ x) : ∀ n, 1 ≤ n → n ≤ L.length → r * L.length ≤ E L n := by
  induction L with
  | nil => intro n h1 h2; simp at h2; omega
  | cons x L ih =>
    intro n h1 h2
    have hL := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    have hnn := E_nonneg L (fun y hy => by have := h y (List.mem_cons_of_mem _ hy); linarith)
    obtain ⟨n, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    rw [E_cons]; simp only [List.length_cons] at h2 ⊢; push_cast
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [E_zero]
      rcases Nat.eq_zero_or_pos L.length with hl | hl
      · rw [hl]; have := hnn 1; push_cast; linarith
      · have := hL 1 le_rfl hl; push_cast at this ⊢; linarith
    · have hl : 1 ≤ L.length := by omega
      have h3 := hL n h0 (by omega)
      have h4 := hnn (n+1)
      have h5 : (1:ℝ) ≤ L.length := by exact_mod_cast hl
      have h6 : r * (r * L.length) ≤ x * E L n := mul_le_mul hx h3 (by positivity) (by linarith)
      have h7 : 2 * (r * L.length) ≤ r * (r * L.length) := mul_le_mul_of_nonneg_right hr (by positivity)
      have h8 : r * 1 ≤ r * L.length := mul_le_mul_of_nonneg_left h5 (by linarith)
      linarith

lemma E_mul (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) : ∀ a b, ((a+b).choose a : ℝ) * E L (a+b) ≤ E L a * E L b := by
  induction L with
  | nil =>
    intro a b
    rcases a with _ | a <;> rcases b with _ | b <;> simp [E]
  | cons x L ih =>
    have hL := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hn := E_nonneg L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    intro a b
    rcases a with _ | a
    · simp [E_zero]
    rcases b with _ | b
    · simp [E_zero]
    have e : a + 1 + (b + 1) = (a + b + 1) + 1 := by ring
    rw [e, E_cons, E_cons, E_cons]
    have h1 := hL (a+1) (b+1)
    have h2 := hL (a+1) b
    have h3 := hL a (b+1)
    rw [e] at h1
    rw [show a+1+b = a+b+1 by ring] at h2
    rw [show a+(b+1) = a+b+1 by ring] at h3
    have h4 : ((a+b+1+1).choose (a+1) : ℝ) = (a+b+1).choose a + (a+b+1).choose (a+1) := by exact_mod_cast Nat.choose_succ_succ _ _
    have h5 : 0 ≤ x^2 * (E L a * E L b) := by have := hn a; have := hn b; positivity
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hx
    calc ((a+b+1+1).choose (a+1) : ℝ) * (E L (a+b+1+1) + x * E L (a+b+1))
        = ((a+b+1+1).choose (a+1) : ℝ) * E L (a+b+1+1) + x * (((a+b+1).choose (a+1) : ℝ) * E L (a+b+1) + ((a+b+1).choose a : ℝ) * E L (a+b+1)) := by rw [h4]; ring
      _ ≤ E L (a+1) * E L (b+1) + x * (E L (a+1) * E L b + E L a * E L (b+1)) + x^2 * (E L a * E L b) := by linarith
      _ = _ := by ring

lemma E_lc (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) : ∀ a b, a ≤ b → E L a * E L (b+2) ≤ E L (a+1) * E L (b+1) := by
  induction L with
  | nil => intro a b _; simp [E]
  | cons x L ih =>
    have hL := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hn := E_nonneg L fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    intro a b hab
    have h1 := hL a b hab
    rcases a with _ | a
    · rw [E_zero, E_cons, E_cons, E_cons, E_zero]
      rw [E_zero] at h1
      have := mul_nonneg hx (mul_nonneg hx (hn b))
      have := mul_nonneg hx (mul_nonneg (hn 1) (hn b))
      have h7 : 0 ≤ x * E L (b+1) := mul_nonneg hx (hn _)
      nlinarith
    · obtain ⟨b, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
      rw [show b+1+2 = (b+2)+1 by ring, show b + 1 + 1 = (b+1)+1 by ring]
      simp only [E_cons]
      have h2 := hL a b (by omega)
      have h3 := hL a (b+1) (by omega)
      have h4 : E L (a+1) * E L (b+1+1) ≤ E L (a+1+1) * E L (b+1) := by
        rcases Nat.lt_or_ge a b with hlt | hge
        · exact hL (a+1) b (by omega)
        · have : a = b := by omega
          subst this; rw [mul_comm]
      have h5 : E L a * E L (b+2+1) ≤ E L (a+1+1) * E L (b+1) := by
        have : b+1+2 = b+2+1 := by ring
        rw [this] at h3; exact h3.trans h4
      have h6 := mul_le_mul_of_nonneg_left h5 hx
      have h7 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hx hx)
      have : b+1+2 = b+2+1 := by ring
      rw [this] at h1
      nlinarith

lemma E_fact (L : List ℝ) (h : ∀ x ∈ L, 0 ≤ x) (n : ℕ) : (n.factorial : ℝ) * E L n ≤ (E L 1)^n := by
  induction n with
  | zero => simp [E_zero]
  | succ n ih =>
    have h1 := E_mul L h 1 n
    have h2 : ((1+n).choose 1 : ℝ) = n+1 := by rw [Nat.choose_one_right]; push_cast; ring
    rw [h2, show 1+n = n+1 by ring] at h1
    have h3 := E_nonneg L h 1
    rw [Nat.factorial_succ]; push_cast
    calc ((n:ℝ)+1) * n.factorial * E L (n+1) = n.factorial * ((n+1) * E L (n+1)) := by ring
      _ ≤ n.factorial * (E L 1 * E L n) := by gcongr
      _ = E L 1 * (n.factorial * E L n) := by ring
      _ ≤ E L 1 * (E L 1)^n := by gcongr
      _ = _ := by ring

lemma prod_coeff (L : List ℝ) : ∀ n, n ≤ L.length → ((L.map fun x => X + C x).prod).coeff (L.length - n) = E L n := by
  induction L with
  | nil => intro n h; simp at h; subst h; simp [E]
  | cons x L ih =>
    intro n h
    rw [List.map_cons, List.prod_cons, add_mul, coeff_add, coeff_C_mul]
    simp only [List.length_cons] at h ⊢
    have hd : ((L.map fun x => X + C x).prod).natDegree ≤ L.length := by
      clear ih h
      induction L with
      | nil => simp
      | cons y L ih2 =>
        rw [List.map_cons, List.prod_cons]
        refine natDegree_mul_le.trans ?_
        have : (X + C y : ℝ[X]).natDegree = 1 := natDegree_X_add_C y
        simp only [List.length_cons]; omega
    rcases n with _ | n
    · rw [Nat.sub_zero, coeff_X_mul, E_zero]
      have := ih 0 (Nat.zero_le _); rw [Nat.sub_zero, E_zero] at this
      rw [this, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
    · rw [E_cons]
      have e1 : L.length + 1 - (n+1) = L.length - n := by omega
      rw [e1, ih n (by omega)]
      congr 1
      rcases Nat.lt_or_ge n L.length with hlt | hge
      · have : L.length - n = (L.length - (n+1)) + 1 := by omega
        rw [this, coeff_X_mul, ih (n+1) (by omega)]
      · have : L.length - n = 0 := by omega
        rw [this, E_big L (n+1) (by omega)]; simp

/-- the shifted Chebyshev (Dickson) polynomials -/
noncomputable def Q (r : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C (3*r)
  | 2 => (X + C (3*r))^2 - C (2*r^2)
  | (n+3) => (X + C (3*r)) * Q r (n+2) - C (r^2) * Q r (n+1)

lemma Q_monic (r : ℝ) : ∀ n, (Q r n).Monic ∧ (Q r n).natDegree = n := by
  have hX : (X + C (3*r) : ℝ[X]).Monic := monic_X_add_C _
  have key : ∀ (p q : ℝ[X]) (n : ℕ), p.Monic → p.natDegree = n+1 → q.natDegree ≤ n → ((X + C (3*r)) * p - q).Monic ∧ ((X + C (3*r)) * p - q).natDegree = n+2 := by
    intro p q n hp hpd hq
    have h1 : ((X + C (3*r)) * p).Monic := hX.mul hp
    have h2 : ((X + C (3*r)) * p).natDegree = n+2 := by rw [hX.natDegree_mul hp, natDegree_X_add_C, hpd]; ring
    have h3 : q.natDegree < ((X + C (3*r)) * p).natDegree := by omega
    have h4 : q.degree < ((X + C (3*r)) * p).degree := degree_lt_degree h3
    exact ⟨h1.sub_of_left h4, by rw [natDegree_sub_eq_left_of_natDegree_lt h3, h2]⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨monic_one, by simp [Q]⟩
    | 1 => exact ⟨hX, natDegree_X_add_C _⟩
    | 2 =>
      have := key (X + C (3*r)) (C (2*r^2)) 0 hX (natDegree_X_add_C _) (natDegree_C _).le
      simpa [Q, sq] using this
    | n+3 =>
      have h1 := ih (n+2) (by omega); have h2 := ih (n+1) (by omega)
      exact key (Q r (n+2)) (C (r^2) * Q r (n+1)) (n+1) h1.1 h1.2 ((natDegree_C_mul_le _ _).trans h2.2.le)

/-- value under the Joukowski parametrisation -/
lemma Q_eval {F : Type*} [Field F] [Algebra ℝ F] (r : ℝ) (w x : F) (hw : w ≠ 0)
    (hx : x + algebraMap ℝ F (3*r) = algebraMap ℝ F r * (w + w⁻¹)) :
    ∀ n, aeval x (Q r (n+1)) = (algebraMap ℝ F r)^(n+1) * (w^(n+1) + (w⁻¹)^(n+1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [Q, map_add, aeval_X, aeval_C]; rw [hx]; ring
    | 1 =>
      simp only [Q, map_sub, map_pow, map_add, aeval_X, aeval_C]; rw [hx]
      simp only [map_mul, map_pow, map_ofNat]
      have hwz := mul_inv_cancel₀ hw
      linear_combination (2 * (algebraMap ℝ F r)^2) * hwz
    | n+2 =>
      have h1 := ih (n+1) (by omega); have h2 := ih n (by omega)
      simp only [Q, map_sub, map_mul, map_add, aeval_X, aeval_C]
      rw [h1, h2]
      have hx' := hx
      simp only [map_mul] at hx'
      rw [hx', map_pow]
      have hwz := mul_inv_cancel₀ hw
      linear_combination ((algebraMap ℝ F r)^(n+3) * ((w⁻¹)^(n+1) + w^(n+1))) * hwz

lemma Q_split (r : ℝ) (hr : 0 < r) (n : ℕ) : ∃ L : List ℝ, L.length = n ∧ (∀ x ∈ L, r ≤ x ∧ x ≤ 5*r) ∧
    Q r n = (L.map fun x => X + C x).prod := by
  rcases n with _ | n
  · exact ⟨[], rfl, by simp, by simp [Q]⟩
  let th : ℕ → ℝ := fun k => (2*k+1)*Real.pi/(2*((n+1:ℕ):ℝ))
  let rt : ℕ → ℝ := fun k => 2*r*Real.cos (th k) - 3*r
  have hroot : ∀ k, (Q r (n+1)).eval (rt k) = 0 := by
    intro k
    have h1 : aeval (((rt k : ℝ)):ℂ) (Q r (n+1)) = 0 := by
      have := Q_eval (F := ℂ) r (Complex.exp (th k * Complex.I)) (rt k : ℂ) (Complex.exp_ne_zero _) (by
        rw [← Complex.exp_neg]
        have h2 : Complex.exp (th k * Complex.I) + Complex.exp (-(th k * Complex.I)) = 2 * Complex.cos (th k) := by
          rw [Complex.cos]; ring_nf
        rw [h2]; simp only [rt, Complex.coe_algebraMap]; push_cast; ring) n
      rw [this]
      have h3 : Complex.exp (th k * Complex.I)^(n+1) + (Complex.exp (th k * Complex.I))⁻¹^(n+1) = 2 * Complex.cos (((n+1:ℕ):ℝ) * th k : ℝ) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.cos]; push_cast; ring_nf
      rw [h3, ← Complex.ofReal_cos]
      have h4 : Real.cos (((n+1:ℕ):ℝ) * th k) = 0 := by
        rw [Real.cos_eq_zero_iff]; refine ⟨k, ?_⟩
        simp only [th]; have : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
        field_simp; push_cast; ring
      rw [h4]; simp
    have h5 : aeval (((rt k : ℝ)):ℂ) (Q r (n+1)) = (((Q r (n+1)).eval (rt k) : ℝ) : ℂ) := by
      rw [← Complex.coe_algebraMap, aeval_algebraMap_apply]; simp
    rw [h5] at h1; exact_mod_cast h1
  have hinj : Set.InjOn rt (Finset.range (n+1)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hcos : Real.cos (th a) = Real.cos (th b) := by simp only [rt] at hab; nlinarith
    have hmem : ∀ k, k < n+1 → th k ∈ Set.Icc 0 Real.pi := by
      intro k hk
      have hp := Real.pi_pos
      have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
      have hk' : (2*(k:ℝ)+1) ≤ 2*((n+1:ℕ):ℝ) := by
        have : 2*k+1 ≤ 2*(n+1) := by omega
        exact_mod_cast this
      refine ⟨by simp only [th]; positivity, ?_⟩
      simp only [th]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have := Real.injOn_cos (hmem a ha) (hmem b hb) hcos
    simp only [th] at this
    have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have hp := Real.pi_pos
    field_simp at this
    have : (a:ℝ) = b := by linarith
    exact_mod_cast this
  obtain ⟨hm, hd⟩ := Q_monic r (n+1)
  have hprod : Q r (n+1) = ∏ k ∈ Finset.range (n+1), (X - C (rt k)) := by
    have hdvd : ∏ k ∈ Finset.range (n+1), (X - C (rt k)) ∣ Q r (n+1) := by
      apply Finset.prod_dvd_of_coprime
      · intro a ha b hb hab
        exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr fun h => hab (hinj ha hb h)).isUnit
      · intro k _; exact dvd_iff_isRoot.mpr (hroot k)
    have hm2 : (∏ k ∈ Finset.range (n+1), (X - C (rt k))).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
    refine eq_of_monic_of_dvd_of_natDegree_le hm2 hm hdvd ?_
    rw [hd, natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
  refine ⟨(List.range (n+1)).map fun k => -(rt k), by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    have h1 := Real.neg_one_le_cos (th k); have h2 := Real.cos_le_one (th k)
    simp only [rt]; constructor <;> nlinarith
  · rw [hprod, List.map_map, Finset.prod_eq_multiset_prod, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.prod_coe]
    congr 1; apply List.map_congr_left; intro k _; simp [sub_eq_add_neg]

/-- growth in the index at a fixed power -/
lemma Q_grow (r : ℝ) (hr : 0 < r) : ∀ n t, 0 ≤ (Q r n).coeff t ∧ 2*r*(Q r n).coeff t ≤ (Q r (n+1)).coeff t := by
  have cs : ∀ (p : ℝ[X]) t, ((X + C (3*r)) * p).coeff t = (if t = 0 then 0 else p.coeff (t-1)) + 3*r*p.coeff t := by
    intro p t; rw [add_mul, coeff_add, coeff_C_mul]
    rcases t with _ | t <;> simp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      intro t
      rcases t with _ | t
      · simp [Q]; linarith
      · have : (Q r 0).coeff (t+1) = 0 := by simp [Q, coeff_one]
        rw [this]; refine ⟨le_rfl, ?_⟩
        rcases t with _ | t
        · simp [Q]
        · simp [Q, coeff_X, coeff_C]
    | 1 =>
      intro t
      have e : (Q r 2).coeff t = (if t = 0 then 0 else (Q r 1).coeff (t-1)) + 3*r*(Q r 1).coeff t - (if t = 0 then 2*r^2 else 0) := by
        have : Q r 2 = (X + C (3*r)) * Q r 1 - C (2*r^2) := by simp only [Q]; ring
        rw [this, coeff_sub, cs, coeff_C]
      have h1 : ∀ t, (Q r 1).coeff t = if t = 0 then 3*r else if t = 1 then 1 else 0 := by
        intro t; rcases t with _ | _ | t <;> simp [Q, coeff_X, coeff_C]
      show 0 ≤ (Q r 1).coeff t ∧ 2*r*(Q r 1).coeff t ≤ (Q r 2).coeff t
      rw [e, h1]
      rcases t with _ | _ | t
      · simp; constructor <;> nlinarith
      · simp [h1]; nlinarith
      · simp [h1]; split_ifs <;> norm_num
    | n+2 =>
      intro t
      have h1 := ih (n+1) (by omega)
      have hpos : ∀ t, 0 ≤ (Q r (n+2)).coeff t := fun t => by
        have := h1 t; nlinarith [this.1, this.2, mul_nonneg hr.le this.1]
      refine ⟨hpos t, ?_⟩
      show 2*r*(Q r (n+2)).coeff t ≤ (Q r (n+3)).coeff t
      have e : (Q r (n+3)).coeff t = (if t = 0 then 0 else (Q r (n+2)).coeff (t-1)) + 3*r*(Q r (n+2)).coeff t - r^2 * (Q r (n+1)).coeff t := by
        have : Q r (n+3) = (X + C (3*r)) * Q r (n+2) - C (r^2) * Q r (n+1) := by simp only [Q]
        rw [this, coeff_sub, cs, coeff_C_mul]
      rw [e]
      have h2 : 0 ≤ (if t = 0 then 0 else (Q r (n+2)).coeff (t-1)) := by split_ifs <;> [exact le_rfl; exact hpos _]
      have h3 := (h1 t).2
      have h4 : r^2 * (Q r (n+1)).coeff t ≤ r/2 * (Q r (n+2)).coeff t := by nlinarith
      nlinarith [hpos t]

lemma Q_pow (r : ℝ) (hr : 0 < r) (n t P : ℕ) : (2*r)^P * (Q r n).coeff t ≤ (Q r (n+P)).coeff t := by
  induction P with
  | zero => simp
  | succ P ih =>
    have := (Q_grow r hr (n+P) t).2
    calc (2*r)^(P+1) * (Q r n).coeff t = 2*r*((2*r)^P * (Q r n).coeff t) := by ring
      _ ≤ 2*r*(Q r (n+P)).coeff t := by gcongr
      _ ≤ _ := this
end CTLN
