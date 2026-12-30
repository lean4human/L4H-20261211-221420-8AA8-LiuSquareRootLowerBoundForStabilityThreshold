import Ctln.Graph
import Ctln.Count
open Finset
open scoped BigOperators
namespace CTLN
noncomputable section
open scoped Classical

abbrev Nd (Γ : ℕ → ℝ) (L : ℕ) := (Σ l : Fin L, Bool × Fin (ss Γ (l+1))) ⊕ (Σ l : Fin L, Fin (dd Γ l))

variable {Γ : ℕ → ℝ} {L : ℕ}

def tf (f : Bool → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ) : Nd Γ L → ℕ
  | .inl ⟨l, (s, i)⟩ => f s l i
  | .inr ⟨l, d⟩ => g l d

lemma sum_tf (f : Bool → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ b : Nd Γ L, tf f g b = ∑ l ∈ range L, (∑ i ∈ range (ss Γ (l+1)), f true l i + ∑ i ∈ range (ss Γ (l+1)), f false l i + ∑ d ∈ range (dd Γ l), g l d) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun l => (∑ i ∈ range (ss Γ (l+1)), f true l i + ∑ i ∈ range (ss Γ (l+1)), f false l i + ∑ d ∈ range (dd Γ l), g l d))]
  refine sum_congr rfl fun l _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [tf]
  rw [Fin.sum_univ_eq_sum_range (fun i => f true l i), Fin.sum_univ_eq_sum_range (fun i => f false l i), Fin.sum_univ_eq_sum_range (fun i => g l i)]

variable (σ : ℕ → ℕ → ℕ → Bool)

def RR : Nd Γ L → Nd Γ L → Prop
  | .inl ⟨l, (s, i)⟩, .inl ⟨l', (s', i')⟩ => (l':ℕ) = l + 1 ∧ s = s' ∧ (i:ℕ) ∈ par Γ (l+1) (ex Γ (l+1+1) i')
  | .inl ⟨l, (s, i)⟩, .inr ⟨l', d⟩ => (l':ℕ) = l + 1 ∧ (i:ℕ) < tt Γ (l+1) ∧ σ l' d i = s
  | .inr _, _ => False

lemma sum_R_on (f : Bool → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ) (l : Fin L) (s : Bool) (i : Fin (ss Γ (l+1))) :
    (∑ a : Nd Γ L, if RR σ a (.inl ⟨l, (s, i)⟩) then tf f g a else 0) = if (l:ℕ) = 0 then 0 else ∑ j ∈ par Γ l (ex Γ (l+1) i), f s (l-1) j := by
  have : ∀ a : Nd Γ L, (if RR σ a (.inl ⟨l, (s, i)⟩) then tf f g a else 0) = tf (fun s' l' i' => if (l:ℕ) = l'+1 ∧ s' = s ∧ i' ∈ par Γ (l'+1) (ex Γ (l'+1+1) i) then f s' l' i' else 0) (fun _ _ => 0) a := by
    intro a; rcases a with ⟨l', s', i'⟩ | ⟨l', d⟩
    · exact if_congr Iff.rfl rfl rfl
    · exact if_neg (fun h => h)
  simp only [this]; rw [sum_tf]
  rcases l with ⟨_ | m, hl⟩
  · simp
  · simp only [Nat.add_sub_cancel]; rw [if_neg (Nat.succ_ne_zero m)]
    rw [sum_eq_single m]
    · have key : ∀ s', ∑ i' ∈ range (ss Γ (m+1)), (if m+1 = m+1 ∧ s' = s ∧ i' ∈ par Γ (m+1) (ex Γ (m+1+1) i) then f s' m i' else 0) = if s' = s then ∑ j ∈ par Γ (m+1) (ex Γ (m+1+1) i), f s' m j else 0 := by
        intro s'
        by_cases hs : s' = s
        · simp only [hs, true_and, if_true]
          rw [← sum_filter]; congr 1; ext j; simp only [mem_filter, mem_range]
          exact ⟨fun h => h.2, fun h => ⟨par_lt Γ h, h⟩⟩
        · simp [hs]
      rw [key, key]; cases s <;> simp
    · intro l' _ hl'
      have : ¬ (m = l') := fun h => hl' h.symm
      simp [this]
    · intro h2; exact absurd (mem_range.mpr (by omega)) h2

lemma sum_R_dig (f : Bool → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ) (l : Fin L) (d : Fin (dd Γ l)) :
    (∑ a : Nd Γ L, if RR σ a (.inr ⟨l, d⟩) then tf f g a else 0) = if (l:ℕ) = 0 then 0 else ∑ j ∈ range (tt Γ l), f (σ l d j) (l-1) j := by
  have : ∀ a : Nd Γ L, (if RR σ a (.inr ⟨l, d⟩) then tf f g a else 0) = tf (fun s' l' i' => if (l:ℕ) = l'+1 ∧ i' < tt Γ (l'+1) ∧ σ l d i' = s' then f s' l' i' else 0) (fun _ _ => 0) a := by
    intro a; rcases a with ⟨l', s', i'⟩ | ⟨l', d⟩
    · exact if_congr Iff.rfl rfl rfl
    · exact if_neg (fun h => h)
  simp only [this]; rw [sum_tf]
  rcases l with ⟨_ | m, hl⟩
  · simp
  · simp only [Nat.add_sub_cancel]; rw [if_neg (Nat.succ_ne_zero m)]
    rw [sum_eq_single m]
    · rw [← sum_add_distrib]; simp only [sum_const_zero, add_zero]
      have hs : range (tt Γ (m+1)) ⊆ range (ss Γ (m+1)) := range_subset_range.mpr (tt_le Γ _)
      rw [← sum_subset hs]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        cases h3 : σ (m+1) d j <;> simp [hj]
      · intro j _ hj; rw [mem_range] at hj; simp [hj]
    · intro l' _ hl'
      have : ¬ (m = l') := fun h => hl' h.symm
      simp [this]
    · intro h2; exact absurd (mem_range.mpr (by omega)) h2

def Wn (Γ : ℕ → ℝ) (p : ℕ) : Bool → ℕ → ℕ → ℕ := fun _ l i => if p ≤ l then walk Γ (p+1) (l-p) i else 0
def Wd (Γ : ℕ → ℝ) (p : ℕ) : ℕ → ℕ → ℕ := fun l _ => if p = l then 1 else if p < l then ∑ i ∈ range (tt Γ l), walk Γ (p+1) (l-p-1) i else 0
def Un (Γ : ℕ → ℝ) : Bool → ℕ → ℕ → ℕ := fun s l i => if s = true then 2^(ex Γ (l+1) i) else 0
def Ud (Γ : ℕ → ℝ) : ℕ → ℕ → ℕ := fun l d => ∑ i ∈ range (tt Γ l), if σ l d i = true then 2^(ex Γ l i) else 0

lemma aa1 (h0 : AA Γ 0 = 0) : aa Γ 1 = 0 := by simp [aa, h0]
lemma tt0 (h0 : AA Γ 0 = 0) : tt Γ 0 = 1 := by simp [tt, aa, h0]

/-- the digit net -/
def net (Γ : ℕ → ℝ) (L : ℕ) (σ : ℕ → ℕ → ℕ → Bool) (h0 : AA Γ 0 = 0) : GNet (Nd Γ L) where
  L := L
  lev := fun | .inl ⟨l, _⟩ => l | .inr ⟨l, _⟩ => l
  R := RR σ
  lk := fun z b => match b with | .inl ⟨l, (s, _)⟩ => (l:ℕ) = 0 ∧ s = z | .inr ⟨l, d⟩ => (l:ℕ) = 0 ∧ σ 0 d 0 = z
  W := fun p => tf (Wn Γ p) (Wd Γ p)
  U := tf (Un Γ) (Ud σ (Γ := Γ) )
  lev_lt := by rintro (⟨l, s, i⟩ | ⟨l, d⟩) <;> exact l.2
  R_lev := by
    rintro (⟨l, s, i⟩ | ⟨l, d⟩) (⟨l', s', i'⟩ | ⟨l', d'⟩) h
    · exact h.1
    · exact h.1
    · exact h.elim
    · exact h.elim
  W_self := by rintro (⟨l, s, i⟩ | ⟨l, d⟩) <;> simp [tf, Wn, Wd, walk]
  W_rec := by
    rintro p (⟨l, s, i⟩ | ⟨l, d⟩) hp
    · rw [sum_R_on]; simp only [tf, Wn]
      have hp' : (l:ℕ) ≠ p := hp
      by_cases h1 : p ≤ (l:ℕ)
      · rw [if_pos h1, if_neg (by omega)]
        have e : (l:ℕ) - p = (l - 1 - p) + 1 := by omega
        rw [e]; simp only [walk]
        have e2 : p + 1 + ((l:ℕ)-1-p) = l := by omega
        rw [e2]; refine sum_congr rfl fun j _ => ?_
        rw [if_pos (by omega)]
      · rw [if_neg h1]; by_cases h2 : (l:ℕ) = 0
        · rw [if_pos h2]
        · rw [if_neg h2, eq_comm]; apply sum_eq_zero; intro j _; rw [if_neg (by omega)]
    · rw [sum_R_dig]; simp only [tf, Wn, Wd]
      have hp' : (l:ℕ) ≠ p := hp
      rw [if_neg (Ne.symm hp')]
      by_cases h1 : p < (l:ℕ)
      · rw [if_pos h1, if_neg (by omega)]
        refine sum_congr rfl fun j _ => ?_
        rw [if_pos (by omega)]; congr 1; omega
      · rw [if_neg h1]; by_cases h2 : (l:ℕ) = 0
        · rw [if_pos h2]
        · rw [if_neg h2, eq_comm]; apply sum_eq_zero; intro j _; rw [if_neg (by omega)]
  U_rec := by
    rintro (⟨l, s, i⟩ | ⟨l, d⟩)
    · rw [sum_R_on]; simp only [tf, Un]
      by_cases h : (l:ℕ) = 0
      · have e : ex Γ ((l:ℕ)+1) i = 0 := by
          have : aa Γ ((l:ℕ)+1) = 0 := by rw [h]; exact aa1 h0
          unfold ex; rw [this]; simp
        rw [e]; simp [h]
      · simp only [h, false_and, if_false, zero_add]
        cases s
        · simp
        · simp only [if_true]; rw [show (l:ℕ) - 1 + 1 = l by omega]; exact (sum_par Γ _ _).symm
    · rw [sum_R_dig]; simp only [tf, Un, Ud]
      by_cases h : (l:ℕ) = 0
      · have key : ∀ m d0 : ℕ, m = 0 → (∑ i ∈ range (tt Γ m), if σ m d0 i = true then 2^(ex Γ m i) else 0) = if σ 0 d0 0 = true then 1 else 0 := by
          rintro _ d0 rfl; rw [tt0 h0, sum_range_one]; simp [ex, aa]
        rw [key _ _ h]; simp [h]
      · simp only [h, false_and, if_false, zero_add]
        refine sum_congr rfl fun j _ => ?_
        rw [show (l:ℕ) - 1 + 1 = l by omega]
  lk_lev := by
    rintro z (⟨l, s, i⟩ | ⟨l, d⟩) h
    · exact h.1
    · exact h.1
  lk_one := by
    rintro (⟨l, s, i⟩ | ⟨l, d⟩) h
    · have h' : (l:ℕ) = 0 := h
      cases s <;> simp [h']
    · have h' : (l:ℕ) = 0 := h
      cases h3 : σ 0 d 0 <;> simp [h', h3]
  par_ex := by
    rintro (⟨l, s, i⟩ | ⟨l, d⟩) h
    · have h' : (l:ℕ) ≠ 0 := h
      have hl := l.2
      have h1 : (l:ℕ) - 1 + 1 = l := by omega
      have h2 := par_nonempty Γ l (ex Γ (l+1) i)
      refine ⟨.inl ⟨⟨l-1, by omega⟩, (s, ⟨min (ex Γ (l+1) i) (aa Γ l), ?_⟩)⟩, ?_⟩
      · show _ < ss Γ ((l:ℕ)-1+1); rw [h1]; exact par_lt Γ h2
      · refine ⟨h1.symm, rfl, ?_⟩
        have key : ∀ m : ℕ, m = (l:ℕ) → min (ex Γ (l+1) i) (aa Γ l) ∈ par Γ m (ex Γ (m+1) i) := by rintro _ rfl; exact h2
        exact key _ h1
    · have h' : (l:ℕ) ≠ 0 := h
      have hl := l.2
      have h1 : (l:ℕ) - 1 + 1 = l := by omega
      refine ⟨.inl ⟨⟨l-1, by omega⟩, (σ l d 0, ⟨0, ?_⟩)⟩, ?_⟩
      · show 0 < ss Γ ((l:ℕ)-1+1); exact (tt_pos Γ _).trans_le (tt_le Γ _)
      · refine ⟨h1.symm, tt_pos Γ _, rfl⟩

lemma lev_tf (h0 : AA Γ 0 = 0) (f : Bool → ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ) (j : ℕ) (hj : j < L) :
    (∑ b, if (net Γ L σ h0).lev b = j then tf f g b else 0) = ∑ i ∈ range (ss Γ (j+1)), f true j i + ∑ i ∈ range (ss Γ (j+1)), f false j i + ∑ d ∈ range (dd Γ j), g j d := by
  have : ∀ b : Nd Γ L, (if (net Γ L σ h0).lev b = j then tf f g b else 0) = tf (fun s l i => if l = j then f s l i else 0) (fun l d => if l = j then g l d else 0) b := by
    rintro (⟨l, s, i⟩ | ⟨l, d⟩) <;> rfl
  simp only [this]; rw [sum_tf, sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · intro h; exact absurd (mem_range.mpr hj) h

lemma lev_W (h0 : AA Γ 0 = 0) (p k : ℕ) (hj : p + k < L) :
    ((∑ b, if (net Γ L σ h0).lev b = p + k then (net Γ L σ h0).W p b else 0 : ℕ) : ℝ) = tot Γ p k := by
  have := lev_tf σ h0 (Wn Γ p) (Wd Γ p) (p+k) hj
  change ((∑ b, if (net Γ L σ h0).lev b = p + k then tf (Wn Γ p) (Wd Γ p) b else 0 : ℕ) : ℝ) = _
  rw [this]
  rcases k with _ | k
  · simp [Wn, Wd, tot, walk]; ring
  · have e1 : p + (k+1) + 1 = p + 1 + (k+1) := by ring
    have e2 : p + (k+1) = p + 1 + k := by ring
    simp only [Wn, Wd, tot, e1]
    have e3 : p + 1 + k - p - 1 = k := by omega
    have e4 : p + 1 + k - p = k + 1 := by omega
    rw [e2]
    simp only [show p ≠ p + 1 + k by omega, show p < p + 1 + k by omega, show p ≤ p + 1 + k by omega, if_true, if_false, e3, e4, sum_const, card_range, smul_eq_mul]
    push_cast; ring

lemma lev_U (h0 : AA Γ 0 = 0) (j : ℕ) (hj : j < L) :
    (∑ b, if (net Γ L σ h0).lev b = j then (net Γ L σ h0).U b else 0) = ∑ i ∈ range (ss Γ (j+1)), 2^(ex Γ (j+1) i) + ∑ d ∈ range (dd Γ j), ∑ i ∈ range (tt Γ j), if σ j d i = true then 2^(ex Γ j i) else 0 := by
  have := lev_tf σ h0 (Un Γ) (Ud σ (Γ := Γ)) j hj
  change (∑ b, if (net Γ L σ h0).lev b = j then tf (Un Γ) (Ud σ (Γ := Γ)) b else 0) = _
  rw [this]; simp [Un, Ud]

lemma sum_q (h0 : AA Γ 0 = 0) (k : ℕ) :
    ((∑ b, (net Γ L σ h0).q k b : ℕ) : ℝ) = ∑ p ∈ range (L - (k+1)), tot Γ p (k+1) := by
  have : ∀ b, (net Γ L σ h0).q k b = ∑ p ∈ range (L - (k+1)), if (net Γ L σ h0).lev b = p + (k+1) then (net Γ L σ h0).W p b else 0 := by
    intro b
    have hb : (net Γ L σ h0).lev b < L := (net Γ L σ h0).lev_lt b
    unfold GNet.q
    split_ifs with h
    · rw [sum_eq_single ((net Γ L σ h0).lev b - (k+1))]
      · rw [if_pos (by omega)]
      · intro p _ hp; rw [if_neg (by omega)]
      · intro h2; exact absurd (mem_range.mpr (by omega)) h2
    · rw [eq_comm]; apply sum_eq_zero; intro p _; rw [if_neg (by omega)]
  simp only [this]; rw [sum_comm, Nat.cast_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  exact lev_W σ h0 p (k+1) (by omega)

lemma card_Nd : (Fintype.card (Nd Γ L) : ℝ) ≤ ∑ l ∈ range L, sz Γ l := by
  have h1 := sum_tf (Γ := Γ) (L := L) (fun _ _ _ => 1) (fun _ _ => 1)
  have h2 : ∀ b : Nd Γ L, tf (fun _ _ _ => 1) (fun _ _ => 1) b = 1 := by rintro (⟨l, s, i⟩ | ⟨l, d⟩) <;> rfl
  simp only [h2, sum_const, card_univ, smul_eq_mul, mul_one, card_range] at h1
  rw [h1]; push_cast
  refine sum_le_sum fun l _ => ?_
  unfold sz; have : (0:ℝ) ≤ dd Γ l * tt Γ l := by positivity
  linarith
end
end CTLN
