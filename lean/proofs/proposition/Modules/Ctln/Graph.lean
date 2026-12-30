import Ctln.Net
import Ctln.Levels
open Finset
open scoped BigOperators
namespace CTLN
noncomputable section
open scoped Classical

/-- a graded net with two sides -/
structure GNet (T : Type) [Fintype T] where
  L : ℕ
  lev : T → ℕ
  R : T → T → Prop
  lk : Bool → T → Prop
  W : ℕ → T → ℕ
  U : T → ℕ
  lev_lt : ∀ b, lev b < L
  R_lev : ∀ a b, R a b → lev b = lev a + 1
  W_self : ∀ b, W (lev b) b = 1
  W_rec : ∀ p b, lev b ≠ p → W p b = ∑ a, if R a b then W p a else 0
  U_rec : ∀ b, U b = (if lk true b then 1 else 0) + ∑ a, if R a b then U a else 0
  lk_lev : ∀ s b, lk s b → lev b = 0
  lk_one : ∀ b, lev b = 0 → (if lk true b then 1 else 0) + (if lk false b then 1 else 0) = 1
  par_ex : ∀ b, lev b ≠ 0 → ∃ a, R a b

namespace GNet
variable {T : Type} [Fintype T] (N : GNet T)

/-- walks of length `k+1` ending at `b` -/
def q (k : ℕ) (b : T) : ℕ := if k + 1 ≤ N.lev b then N.W (N.lev b - (k+1)) b else 0

lemma q_zero (b : T) : N.q 0 b = ∑ a, if N.R a b then 1 else 0 := by
  unfold q
  split_ifs with h
  · rw [N.W_rec _ _ (by omega)]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h2
    · have := N.R_lev a b h2
      have e : N.lev b - (0+1) = N.lev a := by omega
      rw [e, N.W_self]
    · rfl
  · rw [eq_comm]; apply sum_eq_zero; intro a _
    rw [if_neg]; intro h2; have := N.R_lev a b h2; omega

lemma q_succ (k : ℕ) (b : T) : N.q (k+1) b = ∑ a, if N.R a b then N.q k a else 0 := by
  unfold q
  split_ifs with h
  · rw [N.W_rec _ _ (by omega)]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h2 h3 h3
    · have := N.R_lev a b h2
      congr 1; omega
    · have := N.R_lev a b h2; omega
    · rfl
  · rw [eq_comm]; apply sum_eq_zero; intro a _
    split_ifs with h2 h3
    · have := N.R_lev a b h2; omega
    · rfl
    · rfl

lemma q_top (b : T) : N.q N.L b = 0 := by unfold q; rw [if_neg]; have := N.lev_lt b; omega

lemma W0 (p : ℕ) (b : T) (h : N.lev b < p) : N.W p b = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, N.lev b = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    rw [N.W_rec p b (by omega)]; apply sum_eq_zero; intro a _
    split_ifs with h2
    · have := N.R_lev a b h2; exact ih (N.lev a) (by omega) a (by omega) rfl
    · rfl

/-- the polynomial part of `h` -/
def P (y : ℂ) (b : T) : ℂ := ∑ k ∈ range N.L, y^k * N.q k b

lemma P_rec (y : ℂ) (b : T) : N.P y b = (∑ a, if N.R a b then (1:ℂ) else 0) + ∑ a, (if N.R a b then y else 0) * N.P y a := by
  have h1 : N.P y b = ∑ k ∈ range (N.L+1), y^k * N.q k b := by
    rw [sum_range_succ, q_top]; simp [P]
  rw [h1, sum_range_succ', add_comm]
  congr 1
  · rw [q_zero]; push_cast; simp
  · have : ∀ k, y^(k+1) * (N.q (k+1) b : ℂ) = ∑ a, (if N.R a b then y else 0) * (y^k * N.q k a) := by
      intro k; rw [q_succ]; push_cast; rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    simp only [this]; rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [P, mul_sum]

lemma W_step (y : ℂ) (p : ℕ) (b : T) : y^(N.lev b) * (N.W p b : ℂ) = (if N.lev b = p then y^p else 0) + ∑ a, (if N.R a b then y else 0) * (y^(N.lev a) * N.W p a) := by
  split_ifs with h
  · rw [← h, N.W_self, sum_eq_zero]; · simp
    intro a _
    split_ifs with h2
    · have := N.R_lev a b h2; rw [N.W0 _ _ (by omega)]; simp
    · simp
  · rw [N.W_rec _ _ h]; push_cast; rw [mul_sum, zero_add]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h2
    · rw [N.R_lev a b h2]; ring
    · simp

lemma U_step (y : ℂ) (b : T) : y^(N.lev b) * (N.U b : ℂ) = (if N.lk true b then 1 else 0) + ∑ a, (if N.R a b then y else 0) * (y^(N.lev a) * N.U a) := by
  rw [N.U_rec b]; push_cast; rw [mul_add, mul_sum]
  congr 1
  · split_ifs with h
    · rw [N.lk_lev _ _ h]; simp
    · simp
  · refine sum_congr rfl fun a _ => ?_
    split_ifs with h2
    · rw [N.R_lev a b h2]; ring
    · simp

lemma lev_sum (g : ℕ → ℂ) (f : T → ℕ) : ∑ b, g (N.lev b) * (f b : ℂ) = ∑ j ∈ range N.L, g j * ((∑ b, if N.lev b = j then f b else 0 : ℕ) : ℂ) := by
  push_cast; simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (N.lev b)]
  · simp
  · intro j _ hj; rw [if_neg (Ne.symm hj)]; simp
  · intro h; exact absurd (mem_range.mpr (N.lev_lt b)) h
end GNet

variable {Te To : Type} [Fintype Te] [Fintype To] (e : GNet Te) (o : GNet To)

abbrev AT (Te To : Type) := Fin 3 ⊕ Te ⊕ To

def SS : AT Te To → AT Te To → Prop
  | .inl r, .inr (.inl b) => r = 0 ∧ e.lev b = 1
  | .inl r, .inr (.inr b) => r ≠ 0 ∧ o.lev b = 0
  | .inr (.inl a), .inr (.inl b) => e.R a b
  | .inr (.inr a), .inr (.inr b) => o.R a b
  | _, _ => False

def DD : AT Te To → AT Te To → Prop
  | .inl r, .inr (.inr b) => (r = 1 ∧ o.lk true b) ∨ (r = 2 ∧ o.lk false b)
  | _, _ => False

def HH : AT Te To → Prop
  | .inl r => r ≠ 2
  | .inr (.inl b) => e.lk true b
  | .inr (.inr _) => False

def rk : AT Te To → ℕ
  | .inl _ => e.L + o.L + 1
  | .inr (.inl b) => e.L - e.lev b
  | .inr (.inr b) => o.L - o.lev b

lemma rk_S (a b : AT Te To) (h : SS e o a b) : rk e o b < rk e o a := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp only [SS] at h <;> simp only [rk]
  · omega
  · omega
  · have := e.R_lev _ _ h; have := e.lev_lt b; omega
  · have := o.R_lev _ _ h; have := o.lev_lt b; omega

lemma D_S (a b : AT Te To) (h : DD o a b) : SS e o a b := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp only [DD] at h <;> simp only [SS]
  rcases h with h | h
  · exact ⟨by rw [h.1]; decide, o.lk_lev _ _ h.2⟩
  · exact ⟨by rw [h.1]; decide, o.lk_lev _ _ h.2⟩

lemma cover (a : AT Te To) : (∃ g, HH e g ∧ ∀ b, SS e o a b → SS e o g b) ∨ ∃ g, SS e o g a := by
  rcases a with r | a | a
  · left
    by_cases h : r = 2
    · refine ⟨.inl 1, by simp [HH], ?_⟩
      intro b hb; rcases b with b | b | b <;> simp only [SS] at hb ⊢
      · exact absurd hb.1 (by rw [h]; decide)
      · exact ⟨by decide, hb.2⟩
    · exact ⟨.inl r, h, fun b hb => hb⟩
  · by_cases h : e.lev a = 0
    · left; refine ⟨.inl 0, by simp [HH], ?_⟩
      intro b hb; rcases b with b | b | b <;> simp only [SS] at hb ⊢
      have := e.R_lev _ _ hb; exact ⟨trivial, by omega⟩
    · right; obtain ⟨g, hg⟩ := e.par_ex a h; exact ⟨.inr (.inl g), hg⟩
  · right
    by_cases h : o.lev a = 0
    · exact ⟨.inl 1, by decide, h⟩
    · obtain ⟨g, hg⟩ := o.par_ex a h; exact ⟨.inr (.inr g), hg⟩

lemma sum3 (f : AT Te To → ℂ) : ∑ a, f a = f (.inl 0) + f (.inl 1) + f (.inl 2) + ∑ a, f (.inr (.inl a)) + ∑ a, f (.inr (.inr a)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three]; ring

def iv (P : Prop) (x : ℂ) : ℂ := @ite ℂ P (Classical.propDecidable P) x 0

/-- explicit solutions of the adjoint equations -/
theorem adj (l : ℂ) (hl : l ≠ 0) : ∃ k h : AT Te To → ℂ,
    (∀ b, k b = (if HH e b then 1 else 0) + ∑ a, ((if SS e o a b then (l^2)⁻¹ else 0) + (if DD o a b then l⁻¹ else 0)) * k a) ∧
    (∀ b, h b = (l + ∑ a, if SS e o a b then 1 else 0) + ∑ a, ((if SS e o a b then (l^2)⁻¹ else 0) + (if DD o a b then l⁻¹ else 0)) * h a) ∧
    (∑ b, k b = 2 + (∑ j ∈ range e.L, ((l^2)⁻¹)^j * ((∑ b, if e.lev b = j then e.U b + e.W 1 b else 0 : ℕ) : ℂ))
      + (∑ j ∈ range o.L, l⁻¹ * ((l^2)⁻¹)^j * ((∑ b, if o.lev b = j then o.U b else 0 : ℕ) : ℂ))
      + ∑ j ∈ range o.L, ((l^2)⁻¹)^(j+1) * ((∑ b, if o.lev b = j then o.W 0 b else 0 : ℕ) : ℂ)) ∧
    (∑ b, h b = (Fintype.card (AT Te To)) * l + (1 + l⁻¹) * (∑ j ∈ range e.L, ((l^2)⁻¹)^j * ((∑ b, e.q j b : ℕ) : ℂ))
      + (1 + l⁻¹) * (∑ j ∈ range e.L, (if j = 0 then 0 else ((l^2)⁻¹)^(j-1)) * ((∑ b, if e.lev b = j then e.W 1 b else 0 : ℕ) : ℂ))
      + (1 + l⁻¹) * (∑ j ∈ range o.L, ((l^2)⁻¹)^j * ((∑ b, o.q j b : ℕ) : ℂ))
      + (3 + 2 * l⁻¹) * ∑ j ∈ range o.L, ((l^2)⁻¹)^j * ((∑ b, if o.lev b = j then o.W 0 b else 0 : ℕ) : ℂ)) := by
  set y := (l^2)⁻¹ with hy
  set z := l⁻¹ with hz
  have hyz : y * l = z := by rw [hy, hz]; field_simp
  have hzl : z * l = 1 := inv_mul_cancel₀ hl
  let ky : AT Te To → ℂ := fun
    | .inl r => if r = 2 then 0 else 1
    | .inr (.inl b) => y^(e.lev b) * (e.U b : ℂ) + y^(e.lev b) * (e.W 1 b : ℂ)
    | .inr (.inr b) => z * (y^(o.lev b) * (o.U b : ℂ)) + y * (y^(o.lev b) * (o.W 0 b : ℂ))
  let hh : AT Te To → ℂ := fun
    | .inl _ => l
    | .inr (.inl b) => l + (1+z) * e.P y b + (1+z) * ((if e.lev b = 0 then 0 else y^(e.lev b - 1)) * (e.W 1 b : ℂ))
    | .inr (.inr b) => l + (1+z) * o.P y b + (3+2*z) * (y^(o.lev b) * (o.W 0 b : ℂ))
  have W1step : ∀ b, (if e.lev b = 0 then 0 else y^(e.lev b - 1)) * (e.W 1 b : ℂ) = (if e.lev b = 1 then 1 else 0) + ∑ a, (if e.R a b then y else 0) * ((if e.lev a = 0 then 0 else y^(e.lev a - 1)) * (e.W 1 a : ℂ)) := by
    intro b
    by_cases h : e.lev b = 1
    · have : e.W 1 b = 1 := by have := e.W_self b; rwa [h] at this
      rw [this, h, sum_eq_zero]; · simp
      intro a _
      split_ifs with h2 h3 <;> simp
      have := e.R_lev a b h2; omega
    · rw [if_neg h, zero_add, e.W_rec _ _ h]; push_cast; rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases h2 : e.R a b
      · have h3 := e.R_lev a b h2
        rw [if_pos h2, if_pos h2, if_neg (by omega)]
        by_cases h4 : e.lev a = 0
        · rw [e.W0 _ _ (by omega)]; simp
        · rw [if_neg h4, h3, show e.lev a + 1 - 1 = (e.lev a - 1) + 1 by omega]; ring
      · simp [h2]
  refine ⟨ky, hh, ?_, ?_, ?_, ?_⟩
  · intro b
    rcases b with r | b | b
    · simp [ky, HH, SS, DD, Fintype.sum_sum_type]
      split_ifs <;> simp_all
    · rw [sum3]
      change y^(e.lev b) * (e.U b : ℂ) + y^(e.lev b) * (e.W 1 b : ℂ) = (iv (e.lk true b) 1) + (((iv ((0:Fin 3) = 0 ∧ e.lev b = 1) y) + (iv (False) z)) * (if (0:Fin 3) = 2 then 0 else 1) + ((iv ((1:Fin 3) = 0 ∧ e.lev b = 1) y) + (iv (False) z)) * (if (1:Fin 3) = 2 then 0 else 1) + ((iv ((2:Fin 3) = 0 ∧ e.lev b = 1) y) + (iv (False) z)) * (if (2:Fin 3) = 2 then 0 else 1) + ∑ a, ((iv (e.R a b) y) + (iv (False) z)) * (y^(e.lev a) * (e.U a : ℂ) + y^(e.lev a) * (e.W 1 a : ℂ)) + ∑ a : To, ((iv (False) y) + (iv (False) z)) * (z * (y^(o.lev a) * (o.U a : ℂ)) + y * (y^(o.lev a) * (o.W 0 a : ℂ))))
      simp only [iv, if_false, add_zero, zero_mul, sum_const_zero]
      rw [e.U_step y b, e.W_step y 1 b]
      have : ∀ a, (if e.R a b then y else 0) * (y ^ e.lev a * (e.U a:ℂ) + y ^ e.lev a * (e.W 1 a:ℂ)) = (if e.R a b then y else 0) * (y ^ e.lev a * (e.U a:ℂ)) + (if e.R a b then y else 0) * (y ^ e.lev a * (e.W 1 a:ℂ)) := fun a => by ring
      simp only [this, sum_add_distrib]
      by_cases h : e.lev b = 1 <;> simp [h] <;> ring
    · rw [sum3]
      change z * (y^(o.lev b) * (o.U b : ℂ)) + y * (y^(o.lev b) * (o.W 0 b : ℂ)) = (iv (False) 1) + (((iv ((0:Fin 3) ≠ 0 ∧ o.lev b = 0) y) + (iv (((0:Fin 3) = 1 ∧ o.lk true b) ∨ ((0:Fin 3) = 2 ∧ o.lk false b)) z)) * (if (0:Fin 3) = 2 then 0 else 1) + ((iv ((1:Fin 3) ≠ 0 ∧ o.lev b = 0) y) + (iv (((1:Fin 3) = 1 ∧ o.lk true b) ∨ ((1:Fin 3) = 2 ∧ o.lk false b)) z)) * (if (1:Fin 3) = 2 then 0 else 1) + ((iv ((2:Fin 3) ≠ 0 ∧ o.lev b = 0) y) + (iv (((2:Fin 3) = 1 ∧ o.lk true b) ∨ ((2:Fin 3) = 2 ∧ o.lk false b)) z)) * (if (2:Fin 3) = 2 then 0 else 1) + ∑ a : Te, ((iv (False) y) + (iv (False) z)) * (y^(e.lev a) * (e.U a : ℂ) + y^(e.lev a) * (e.W 1 a : ℂ)) + ∑ a : To, ((iv (o.R a b) y) + (iv (False) z)) * (z * (y^(o.lev a) * (o.U a : ℂ)) + y * (y^(o.lev a) * (o.W 0 a : ℂ))))
      simp only [iv, if_false, add_zero, zero_mul, sum_const_zero]
      rw [o.U_step y b, o.W_step y 0 b]
      have : ∀ a, (if o.R a b then y else 0) * (z * (y ^ o.lev a * (o.U a:ℂ)) + y * (y ^ o.lev a * (o.W 0 a:ℂ))) = z * ((if o.R a b then y else 0) * (y ^ o.lev a * (o.U a:ℂ))) + y * ((if o.R a b then y else 0) * (y ^ o.lev a * (o.W 0 a:ℂ))) := fun a => by ring
      simp only [this, sum_add_distrib, ← mul_sum]
      by_cases h : o.lev b = 0 <;> by_cases h2 : o.lk true b <;> simp [h, h2] <;> ring
  · intro b
    rcases b with r | b | b
    · simp [hh, SS, DD, Fintype.sum_sum_type]
    · rw [sum3, sum3]
      change l + (1+z) * e.P y b + (1+z) * ((if e.lev b = 0 then 0 else y^(e.lev b - 1)) * (e.W 1 b : ℂ)) = (l + ((iv ((0:Fin 3) = 0 ∧ e.lev b = 1) 1) + (iv ((1:Fin 3) = 0 ∧ e.lev b = 1) 1) + (iv ((2:Fin 3) = 0 ∧ e.lev b = 1) 1) + (∑ a, iv (e.R a b) 1) + ∑ a : To, iv (False) 1)) + (((iv ((0:Fin 3) = 0 ∧ e.lev b = 1) y) + (iv (False) z)) * l + ((iv ((1:Fin 3) = 0 ∧ e.lev b = 1) y) + (iv (False) z)) * l + ((iv ((2:Fin 3) = 0 ∧ e.lev b = 1) y) + (iv (False) z)) * l + (∑ a, ((iv (e.R a b) y) + (iv (False) z)) * (l + (1+z) * e.P y a + (1+z) * ((if e.lev a = 0 then 0 else y^(e.lev a - 1)) * (e.W 1 a : ℂ)))) + ∑ a : To, ((iv (False) y) + (iv (False) z)) * (l + (1+z) * o.P y a + (3+2*z) * (y^(o.lev a) * (o.W 0 a : ℂ))))
      simp only [iv, if_false, add_zero, zero_mul, sum_const_zero]
      rw [W1step b, e.P_rec y b]
      have : ∀ a, (if e.R a b then y else 0) * (l + (1+z) * e.P y a + (1+z) * ((if e.lev a = 0 then 0 else y^(e.lev a - 1)) * (e.W 1 a : ℂ))) = z * (if e.R a b then 1 else 0) + (1+z) * ((if e.R a b then y else 0) * e.P y a) + (1+z) * ((if e.R a b then y else 0) * ((if e.lev a = 0 then 0 else y^(e.lev a - 1)) * (e.W 1 a : ℂ))) := by
        intro a
        by_cases h : e.R a b
        · simp only [h, if_true]; linear_combination hyz
        · simp [h]
      simp only [this, sum_add_distrib, ← mul_sum]
      by_cases h : e.lev b = 1
      · simp [h]; linear_combination -hyz
      · simp [h]; ring
    · rw [sum3, sum3]
      change l + (1+z) * o.P y b + (3+2*z) * (y^(o.lev b) * (o.W 0 b : ℂ)) = (l + ((iv ((0:Fin 3) ≠ 0 ∧ o.lev b = 0) 1) + (iv ((1:Fin 3) ≠ 0 ∧ o.lev b = 0) 1) + (iv ((2:Fin 3) ≠ 0 ∧ o.lev b = 0) 1) + (∑ a : Te, iv (False) 1) + ∑ a : To, iv (o.R a b) 1)) + (((iv ((0:Fin 3) ≠ 0 ∧ o.lev b = 0) y) + (iv (((0:Fin 3) = 1 ∧ o.lk true b) ∨ ((0:Fin 3) = 2 ∧ o.lk false b)) z)) * l + ((iv ((1:Fin 3) ≠ 0 ∧ o.lev b = 0) y) + (iv (((1:Fin 3) = 1 ∧ o.lk true b) ∨ ((1:Fin 3) = 2 ∧ o.lk false b)) z)) * l + ((iv ((2:Fin 3) ≠ 0 ∧ o.lev b = 0) y) + (iv (((2:Fin 3) = 1 ∧ o.lk true b) ∨ ((2:Fin 3) = 2 ∧ o.lk false b)) z)) * l + (∑ a : Te, ((iv (False) y) + (iv (False) z)) * (l + (1+z) * e.P y a + (1+z) * ((if e.lev a = 0 then 0 else y^(e.lev a - 1)) * (e.W 1 a : ℂ)))) + ∑ a : To, ((iv (o.R a b) y) + (iv (False) z)) * (l + (1+z) * o.P y a + (3+2*z) * (y^(o.lev a) * (o.W 0 a : ℂ))))
      simp only [iv, if_false, add_zero, zero_mul, sum_const_zero]
      rw [o.W_step y 0 b, o.P_rec y b]
      have : ∀ a, (if o.R a b then y else 0) * (l + (1+z) * o.P y a + (3+2*z) * (y^(o.lev a) * (o.W 0 a : ℂ))) = z * (if o.R a b then 1 else 0) + (1+z) * ((if o.R a b then y else 0) * o.P y a) + (3+2*z) * ((if o.R a b then y else 0) * (y^(o.lev a) * (o.W 0 a : ℂ))) := by
        intro a
        by_cases h : o.R a b
        · simp only [h, if_true]; linear_combination hyz
        · simp [h]
      simp only [this, sum_add_distrib, ← mul_sum]
      by_cases h : o.lev b = 0
      · have h1 := o.lk_one b h
        by_cases h2 : o.lk true b <;> by_cases h3 : o.lk false b <;> simp [h2, h3] at h1
        · simp [h, h2, h3]; linear_combination -2*hyz - hzl
        · simp [h, h2, h3]; linear_combination -2*hyz - hzl
      · have h2 : ¬ o.lk true b := fun h2 => h (o.lk_lev _ _ h2)
        have h3 : ¬ o.lk false b := fun h2 => h (o.lk_lev _ _ h2)
        simp [h, h2, h3]; ring
  · simp only [Fintype.sum_sum_type, ky, Fin.sum_univ_three]
    have h1 := e.lev_sum (fun j => y^j) (fun b => e.U b + e.W 1 b)
    have h2 := o.lev_sum (fun j => z * y^j) (fun b => o.U b)
    have h3 := o.lev_sum (fun j => y^(j+1)) (fun b => o.W 0 b)
    rw [← h1, ← h2, ← h3, add_assoc _ (∑ b, _) (∑ b, _), ← sum_add_distrib]
    have e1 : ∑ b, (y ^ e.lev b * (e.U b:ℂ) + y ^ e.lev b * (e.W 1 b:ℂ)) = ∑ b, y ^ e.lev b * ((e.U b + e.W 1 b : ℕ):ℂ) := sum_congr rfl fun b _ => by push_cast; ring
    have e2 : ∑ b, (z * (y ^ o.lev b * (o.U b:ℂ)) + y * (y ^ o.lev b * (o.W 0 b:ℂ))) = ∑ b, (z * y ^ o.lev b * (o.U b:ℂ) + y ^ (o.lev b + 1) * (o.W 0 b:ℂ)) := sum_congr rfl fun b _ => by ring
    rw [e1, e2]
    rw [if_neg (by decide : ¬ (0:Fin 3) = 2), if_neg (by decide : ¬ (1:Fin 3) = 2)]
    simp only [if_true]; ring
  · simp only [Fintype.sum_sum_type, hh, sum_add_distrib, ← mul_sum]
    have h1 := e.lev_sum (fun j => if j = 0 then 0 else y^(j-1)) (fun b => e.W 1 b)
    have h3 := o.lev_sum (fun j => y^j) (fun b => o.W 0 b)
    have p1 : ∑ b, e.P y b = ∑ j ∈ range e.L, y^j * ((∑ b, e.q j b : ℕ) : ℂ) := by
      simp only [GNet.P]; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      push_cast; rw [mul_sum]
    have p2 : ∑ b, o.P y b = ∑ j ∈ range o.L, y^j * ((∑ b, o.q j b : ℕ) : ℂ) := by
      simp only [GNet.P]; rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      push_cast; rw [mul_sum]
    rw [← h1, ← h3, ← p1, ← p2]
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
end
end CTLN
