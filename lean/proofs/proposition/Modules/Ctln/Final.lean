import Ctln.Main
import Ctln.Bounded
open scoped Matrix
open Finset

namespace CTLN

lemma noBad_reindex {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (φ : W ≃ V) (N : Matrix V V ℝ) (c : ℝ)
    (h : NoBad N c) : NoBad (N.submatrix φ φ) c := by
  intro l u μ hl hu hN hsum
  refine h l (u ∘ φ.symm) μ hl ?_ ?_ ?_
  · intro h0; apply hu; funext i
    have := congrFun h0 (φ i); simpa using this
  · intro i
    have := hN (φ.symm i)
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
    rw [← φ.sum_comp]; simpa using this
  · rw [← hsum, ← φ.sum_comp]; simp

theorem exists_good (M n : ℕ) (hM : 10^16 ≤ M) (hn : 2*10^17 * M^2 ≤ n) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, (∀ i j, N i j = 0 ∨ N i j = 1) ∧ (∀ i, N i i = 0) ∧ (∃ i j, i ≠ j ∧ N i j = 1) ∧
      Good N ((M:ℝ)/100 - 1) := by
  classical
  obtain ⟨G, O, h, hmain⟩ := main_net M hM
  have hMr : (10^16:ℝ) ≤ M := by exact_mod_cast hM
  have hA := cA_le h
  have hnr : 2*10^17 * (M:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hM2 : (1:ℝ) ≤ (M:ℝ)^2 := by nlinarith
  have hle : 1 + 2 * cA M G O ≤ n := by
    have : ((1 + 2 * cA M G O : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨K, hK⟩ : ∃ K, n = 1 + 2 * cA M G O + K := ⟨n - (1 + 2 * cA M G O), by omega⟩
  have hKr : 10^17 * (M:ℝ)^2 ≤ K := by
    have : (n:ℝ) = 1 + 2 * cA M G O + K := by rw [hK]; push_cast; ring
    linarith
  obtain ⟨N, h01, hd, ⟨a, b, hab, hNab⟩, ⟨v, hv, hv1⟩, hNB⟩ := hmain K hKr
  have hcard : Fintype.card (Fin n) = Fintype.card (VV M G O K) := by
    have : cA M G O = Fintype.card (AT (Nd G M) (Nd O (M-1))) := rfl
    simp only [VV, Vtx, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this ⊢
    omega
  let φ : Fin n ≃ VV M G O K := Fintype.equivOfCardEq hcard
  haveI : Nonempty (Fin n) := ⟨φ.symm a⟩
  refine ⟨N.submatrix φ φ, fun i j => h01 _ _, fun i => hd _, ⟨φ.symm a, φ.symm b, fun e => hab (φ.symm.injective e), by simpa using hNab⟩, ?_⟩
  refine reduction _ _ (by rw [lt_div_iff₀ (by norm_num)]; linarith) (v ∘ φ) (fun i => hv _) ?_ (noBad_reindex φ N _ hNB)
  intro i
  rw [← hv1 (φ i)]
  simp only [Function.comp, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [φ.sum_comp (fun j => N (φ i) j * v j)]

end CTLN
