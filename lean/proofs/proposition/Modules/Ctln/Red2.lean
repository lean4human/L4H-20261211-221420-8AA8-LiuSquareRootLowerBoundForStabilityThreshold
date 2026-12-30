import Ctln.Red
open Matrix Finset Filter Topology Polynomial
open scoped BigOperators
namespace CTLN
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- the conclusion we want for a non-edge matrix `N` and ratio `q` -/
def Good (N : Matrix V V ℝ) (q : ℝ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧ ε < δ / (1 + δ) ∧ δ * (1 - ε) / ε = q ∧
    (∃ x : V → ℝ, (∀ i, 0 < x i) ∧ Amat N ε δ *ᵥ x = 1) ∧
    (∀ z : ℂ, z.re ≤ 0 → (z • (1 : Matrix V V ℂ) - (Amat N ε δ).map Complex.ofReal).det ≠ 0) ∧
    (∀ s : Finset V, s.Nonempty →
      ((Amat N ε δ).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).det ≠ 0 ∧
      ∀ j : ↥s, (((Amat N ε δ).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol j (fun _ => 1)).det ≠ 0)

/-- polynomial version of `(1-ε) A` -/
noncomputable def Pmat (N : Matrix V V ℝ) (c : ℝ) : Matrix V V ℝ[X] :=
  fun i j => (if i = j then X * (1 - X) else 0) + (1 - X)^2 + X * (C c - X) * C (N i j)

lemma Pmat_eval (N : Matrix V V ℝ) (c ε : ℝ) (he : ε ≠ 1) (i j : V) :
    (Pmat N c i j).eval ε = (1-ε) * Amat N ε ((c-1)*ε/(1-ε)) i j := by
  have h1 : (1-ε) ≠ 0 := sub_ne_zero.mpr he.symm
  simp only [Pmat, Amat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> simp <;> field_simp <;> ring

lemma ker_det {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) (h : ∀ x, M *ᵥ x = 0 → x = 0) : M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  exact hv (h v hv')

lemma nondeg_finite (N : Matrix V V ℝ) (c : ℝ) (hc : 2 < c) :
    ∃ Bad : Finset ℝ, ∀ ε, 0 < ε → ε < 1 → ε ∉ Bad → ∀ s : Finset V, s.Nonempty →
      ((Amat N ε ((c-1)*ε/(1-ε))).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).det ≠ 0 ∧
      ∀ j : ↥s, (((Amat N ε ((c-1)*ε/(1-ε))).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol j (fun _ => 1)).det ≠ 0 := by
  classical
  let P1 : Finset V → ℝ[X] := fun s => ((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).det
  let P2 : (s : Finset V) → ↥s → ℝ[X] := fun s j =>
    (((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol j (fun _ => 1)).det
  have evc : ∀ i j : V, (Pmat N c i j).eval c = (1-c) * ((if i = j then c else 0) - (c-1)) := by
    intro i j; simp only [Pmat]; split_ifs <;> simp <;> ring
  have n1 : ∀ s : Finset V, s.Nonempty → P1 s ≠ 0 := by
    intro s hs h0
    have h1 : (P1 s).eval c = 0 := by rw [h0]; simp
    have h2 : (P1 s).eval c = (Matrix.map ((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)) (eval c)).det := by
      simpa using (RingHom.map_det (evalRingHom c) _)
    rw [h2] at h1
    refine ker_det _ (fun x hx => ?_) h1
    have hr : ∀ i : ↥s, c * x i = (c-1) * ∑ j, x j := by
      intro i
      have := congrFun hx i
      simp only [mulVec, dotProduct, Matrix.map_apply, submatrix_apply, evc, Pi.zero_apply] at this
      have e : ∑ j : ↥s, (1-c) * ((if (i:V) = (j:V) then c else 0) - (c-1)) * x j = (1-c) * (c * x i - (c-1) * ∑ j, x j) := by
        have : ∀ j : ↥s, (1-c) * ((if (i:V) = (j:V) then c else 0) - (c-1)) * x j
            = (1-c) * ((if i = j then c * x j else 0)) - (1-c)*(c-1) * x j := by
          intro j; by_cases h : i = j
          · subst h; simp; ring
          · have : (i:V) ≠ j := fun h' => h (Subtype.ext h'); simp [h, this]; ring
        rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp; ring
      rw [e] at this
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hS : (c - (c-1) * (Fintype.card ↥s)) * ∑ j, x j = 0 := by
      have : ∑ i : ↥s, c * x i = ∑ i : ↥s, (c-1) * ∑ j, x j := Finset.sum_congr rfl fun i _ => hr i
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    have hne : (c - (c-1) * (Fintype.card ↥s)) ≠ 0 := by
      have hpos : 1 ≤ Fintype.card ↥s := by rw [Fintype.card_coe]; exact hs.card_pos
      rcases hpos.eq_or_lt with h | h
      · rw [← h]; push_cast; intro h'; linarith
      · have : (2:ℝ) ≤ Fintype.card ↥s := by exact_mod_cast h
        nlinarith
    have hS0 := (mul_eq_zero.mp hS).resolve_left hne
    ext i
    have := hr i
    rw [hS0, mul_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  have n2 : ∀ (s : Finset V) (j : ↥s), P2 s j ≠ 0 := by
    intro s k h0
    have h1 : (P2 s k).eval c = 0 := by rw [h0]; simp
    have h2 : (P2 s k).eval c = (Matrix.map (((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol k (fun _ => 1)) (eval c)).det := by
      simpa using (RingHom.map_det (evalRingHom c) _)
    rw [h2] at h1
    refine ker_det _ (fun x hx => ?_) h1
    have hr : ∀ i : ↥s, x k + (1-c) * ((if i = k then 0 else c * x i) - (c-1) * ∑ j ∈ Finset.univ.erase k, x j) = 0 := by
      intro i
      have := congrFun hx i
      simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at this
      simp only [updateCol_self, eval_one, one_mul] at this
      have e : ∑ j ∈ Finset.univ.erase k, (((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol k (fun _ => 1) i j).eval c * x j
          = (1-c) * ((if i = k then 0 else c * x i) - (c-1) * ∑ j ∈ Finset.univ.erase k, x j) := by
        have : ∀ j ∈ Finset.univ.erase k, (((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol k (fun _ => 1) i j).eval c * x j
            = (1-c) * (if i = j then c * x j else 0) - (1-c)*(c-1) * x j := by
          intro j hj
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          rw [updateCol_ne hjk, submatrix_apply, evc]
          by_cases h : i = j
          · subst h; simp; ring
          · have : (i:V) ≠ j := fun h' => h (Subtype.ext h'); simp [h, this]; ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
        by_cases h : i = k <;> simp [h] <;> ring
      rw [e] at this; exact this
    have hk := hr k
    simp only [if_true] at hk
    have hi : ∀ i, i ≠ k → x i = 0 := by
      intro i hik
      have := hr i
      simp only [hik, if_false] at this
      have h3 : (1-c) * (c * x i) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h | h
      · linarith
      · exact (mul_eq_zero.mp h).resolve_left (by linarith)
    have hs0 : ∑ j ∈ Finset.univ.erase k, x j = 0 := Finset.sum_eq_zero fun j hj => hi j (Finset.ne_of_mem_erase hj)
    rw [hs0] at hk
    ext i
    by_cases h : i = k
    · subst h; simpa using hk
    · exact hi i h
  refine ⟨(Finset.univ.biUnion fun s : Finset V => (P1 s).roots.toFinset) ∪
    (Finset.univ.biUnion fun s : Finset V => Finset.univ.biUnion fun j : ↥s => (P2 s j).roots.toFinset), ?_⟩
  intro ε h0 h1 hb s hs
  have he : ε ≠ 1 := h1.ne
  have h1e : (1-ε) ≠ 0 := by linarith
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists, Multiset.mem_toFinset] at hb
  constructor
  · intro hd
    apply hb.1 s
    rw [mem_roots (n1 s hs), IsRoot.def]
    have h2 : (P1 s).eval ε = (Matrix.map ((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)) (eval ε)).det := by
      simpa using (RingHom.map_det (evalRingHom ε) _)
    rw [h2]
    have : Matrix.map ((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)) (eval ε)
        = (1-ε) • ((Amat N ε ((c-1)*ε/(1-ε))).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)) := by
      ext i j; simp [Pmat_eval N c ε he]
    rw [this, det_smul, hd, mul_zero]
  · intro j hd
    apply hb.2 s j
    rw [mem_roots (n2 s j), IsRoot.def]
    have h2 : (P2 s j).eval ε = (Matrix.map (((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol j (fun _ => 1)) (eval ε)).det := by
      simpa using (RingHom.map_det (evalRingHom ε) _)
    rw [h2]
    have : Matrix.map (((Pmat N c).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol j (fun _ => 1)) (eval ε)
        = (((Amat N ε ((c-1)*ε/(1-ε))).submatrix (fun i : ↥s => i.val) (fun j : ↥s => j.val)).updateCol j (fun _ => 1))
          * Matrix.diagonal (fun k => if k = j then 1 else (1-ε)) := by
      ext i k
      rw [mul_diagonal, Matrix.map_apply]
      by_cases h : k = j
      · subst h; simp
      · rw [updateCol_ne h, updateCol_ne h]; simp [Pmat_eval N c ε he, h]; ring
    rw [this, det_mul, hd, zero_mul]

theorem reduction [Nonempty V] (N : Matrix V V ℝ) (c : ℝ) (hc : 2 < c)
    (v : V → ℝ) (hv : ∀ i, 0 < v i) (hv1 : ∀ i, v i + c * (N *ᵥ v) i = 1) (hN : NoBad N c) :
    Good N (c-1) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨Bad, hBad⟩ := nondeg_finite N c hc
  obtain ⟨η, hη, hpert⟩ := noBad_pert N c hc0 hN
  -- invertibility of b + N at b = 1/c
  have hdet : ((1/c) • (1 : Matrix V V ℝ) + N).det ≠ 0 := by
    apply ker_det
    intro w hw
    have hw' : ∀ i, (N *ᵥ w) i = -(1/c) * w i := by
      intro i
      have := congrFun hw i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      linarith
    have hv2 : ∀ i, (N *ᵥ v) i = (1/c) - (1/c) * v i := by
      intro i; have := hv1 i; field_simp; linarith
    set σ := ∑ i, v i
    have hσ : 0 < σ := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
    set r := (∑ i, w i) / σ
    by_contra hw0
    let u : V → ℝ := fun i => w i - r * v i
    have hNu : ∀ i, (N *ᵥ u) i = -(1/c) * u i - r / c := by
      intro i
      have : N *ᵥ u = N *ᵥ w - r • (N *ᵥ v) := by
        rw [← mulVec_smul, ← mulVec_sub]; rfl
      rw [this]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw', hv2, u]; ring
    have hsum : ∑ i, u i = 0 := by
      simp only [u, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [r]; field_simp; simp [σ]
    by_cases hu : u = 0
    · have hwr : ∀ i, w i = r * v i := fun i => by have := congrFun hu i; simp only [u, Pi.zero_apply] at this; linarith
      obtain ⟨i⟩ := ‹Nonempty V›
      have := hNu i
      rw [hu] at this; simp at this
      rcases this with h | h
      · apply hw0; ext j; rw [hwr j, h]; simp
      · linarith
    · refine hN (-(1/c) : ℝ) (fun i => (u i : ℂ)) (-(r/c) : ℝ) (by simp [neg_div]) ?_ ?_ ?_
      · intro h; apply hu; ext i; have := congrFun h i; simpa using this
      · intro i
        have := hNu i
        simp only [mulVec, dotProduct] at this
        have h2 := congrArg (fun x : ℝ => (x:ℂ)) this
        push_cast at h2 ⊢
        rw [h2]; ring
      · have h2 := congrArg (fun x : ℝ => (x:ℂ)) hsum
        push_cast at h2; exact h2
  let Y : ℝ → V → ℝ := fun b => b • ((b • (1 : Matrix V V ℝ) + N)⁻¹ *ᵥ 1)
  have hMc : Continuous (fun b : ℝ => b • (1 : Matrix V V ℝ) + N) := by fun_prop
  have hdc : ∀ᶠ b in 𝓝 (1/c), (b • (1 : Matrix V V ℝ) + N).det ≠ 0 :=
    (hMc.matrix_det.continuousAt).eventually_ne hdet
  have hYc : ContinuousAt Y (1/c) := by
    have h1 : ContinuousAt (fun b : ℝ => (b • (1 : Matrix V V ℝ) + N)⁻¹) (1/c) := by
      have : (fun b : ℝ => (b • (1 : Matrix V V ℝ) + N)⁻¹) = fun b => ((b • (1 : Matrix V V ℝ) + N).det)⁻¹ • (b • (1 : Matrix V V ℝ) + N).adjugate := by
        funext b; rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [this]
      exact (hMc.matrix_det.continuousAt.inv₀ hdet).smul hMc.matrix_adjugate.continuousAt
    have h2 : ContinuousAt (fun b : ℝ => (b • (1 : Matrix V V ℝ) + N)⁻¹ *ᵥ (1 : V → ℝ)) (1/c) := by
      have hc2 : Continuous (fun M : Matrix V V ℝ => M *ᵥ (1 : V → ℝ)) := by fun_prop
      exact hc2.continuousAt.comp h1
    exact continuousAt_id.smul h2
  have hYv : Y (1/c) = v := by
    have e : ((1/c) • (1 : Matrix V V ℝ) + N) *ᵥ v = (1/c) • 1 := by
      ext i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
      have := hv1 i; field_simp; linarith
    simp only [Y]
    rw [← mulVec_smul, ← e, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  have hYpos : ∀ᶠ b in 𝓝 (1/c), ∀ i, 0 < Y b i := by
    rw [Filter.eventually_all]
    intro i
    have : ContinuousAt (fun b => Y b i) (1/c) := (continuousAt_pi.mp hYc) i
    exact this.eventually_const_lt (by show 0 < Y (1/c) i; rw [hYv]; exact hv i)
  -- the curves
  let bf : ℝ → ℝ := fun ε => (1-ε)/(c-ε)
  let τf : ℝ → ℝ := fun ε => ε*(c-ε)/(1-ε)^2
  have hbc : Tendsto bf (𝓝[>] 0) (𝓝 (1/c)) := by
    have : ContinuousAt bf 0 := by
      apply ContinuousAt.div <;> [fun_prop; fun_prop; simpa using hc0.ne']
    have h := this.tendsto; simp only [bf, sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hτc : Tendsto τf (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt τf 0 := by
      apply ContinuousAt.div <;> [fun_prop; fun_prop; norm_num]
    have h := this.tendsto; simp only [τf, sub_zero, zero_mul, zero_div] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hsm : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 ∧ ε ∉ Bad ∧ τf ε < η ∧ |bf ε - 1/c| < η ∧
      (∀ i, 0 < Y (bf ε) i) ∧ (bf ε • (1 : Matrix V V ℝ) + N).det ≠ 0 := by
    have a1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := eventually_mem_nhdsWithin
    have a2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    have a3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∉ Bad := by
      have hf : ((Bad.erase 0 : Finset ℝ) : Set ℝ)ᶜ ∈ 𝓝 (0:ℝ) :=
        (Bad.erase 0).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [nhdsWithin_le_nhds hf, a1] with ε h1 h2 h3
      exact h1 (by simp [h3, h2.ne'])
    have a4 := hτc.eventually_lt_const hη
    have a5 : ∀ᶠ ε in 𝓝[>] (0:ℝ), |bf ε - 1/c| < η := by
      have := hbc.eventually (Metric.ball_mem_nhds _ hη)
      simpa [Real.dist_eq] using this
    filter_upwards [a1, a2, a3, a4, a5, hbc.eventually hYpos, hbc.eventually hdc] with ε h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨ε, h0, h1, hnb, hτ, hb, hpos, hdd⟩ := hsm.exists
  have h1e : 0 < 1 - ε := by linarith
  have hce : 0 < c - ε := by linarith
  set δ := (c-1)*ε/(1-ε) with hδ
  have hδ0 : 0 < δ := div_pos (mul_pos (by linarith) h0) h1e
  have hsumd : δ + ε = ε*(c-ε)/(1-ε) := by rw [hδ]; field_simp; ring
  have hsd : 0 < δ + ε := by linarith
  have hbe : bf ε * (δ+ε) = ε := by rw [hsumd]; simp only [bf]; field_simp
  have hτe : τf ε * (1-ε) = δ+ε := by rw [hsumd]; simp only [τf]; field_simp
  have hb0 : 0 < bf ε := div_pos h1e hce
  have hτ0 : 0 < τf ε := by simp only [τf]; positivity
  refine ⟨ε, δ, h0, h1, hδ0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith), hδ]
    have : (c-1)*ε/(1-ε) - ε * (1 + (c-1)*ε/(1-ε)) = ε*(c-2) := by field_simp; ring
    nlinarith [mul_pos h0 (show 0 < c-2 by linarith)]
  · rw [hδ]; field_simp
  · set y := Y (bf ε) with hy
    have hyeq : ∀ i, bf ε * y i + (N *ᵥ y) i = bf ε := by
      have : (bf ε • (1 : Matrix V V ℝ) + N) *ᵥ y = bf ε • 1 := by
        simp only [hy, Y]
        rw [mulVec_smul, mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdd), one_mulVec]
      intro i; have := congrFun this i
      simpa [add_mulVec, smul_mulVec] using this
    set Sg := ∑ i, y i
    have hSg : 0 < Sg := Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty
    have hden : 0 < ε + (1-ε)*Sg := by positivity
    refine ⟨fun i => y i / (ε + (1-ε)*Sg), fun i => div_pos (hpos i) hden, ?_⟩
    ext i
    rw [Amat_mulVec]
    have e1 : (N *ᵥ fun i => y i / (ε + (1-ε)*Sg)) i = (N *ᵥ y) i / (ε + (1-ε)*Sg) := by
      simp only [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
    rw [e1, ← Finset.sum_div]
    have e2 : (N *ᵥ y) i = bf ε - bf ε * y i := by linarith [hyeq i]
    rw [e2]
    have : ε * (y i / (ε + (1-ε)*Sg)) + (1-ε) * (Sg / (ε + (1-ε)*Sg)) + (δ+ε) * ((bf ε - bf ε * y i)/(ε + (1-ε)*Sg))
        = (ε * y i + (1-ε)*Sg + (bf ε * (δ+ε)) * (1 - y i)) / (ε + (1-ε)*Sg) := by field_simp
    rw [this, hbe, Pi.one_apply, div_eq_one_iff_eq hden.ne']; ring
  · intro z hz hdz
    obtain ⟨u, hu, hu'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdz
    have hsdC : ((δ+ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsd.ne'
    have hrow : ∀ i, (ε:ℂ) * u i + (1-ε) * ∑ j, u j + (δ+ε) * ∑ j, (N i j : ℂ) * u j = z * u i := by
      intro i
      have := congrFun hu' i
      simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      have e : ((Amat N ε δ).map Complex.ofReal *ᵥ u) i = (ε:ℂ) * u i + (1-ε) * ∑ j, u j + (δ+ε) * ∑ j, (N i j : ℂ) * u j := by
        simp only [mulVec, dotProduct, Matrix.map_apply, Amat, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Matrix.one_apply]
        have : ∀ j, (((ε * (if i = j then 1 else 0) + (1-ε) + (δ+ε) * N i j : ℝ)) : ℂ) * u j
            = (if i = j then (ε:ℂ) * u j else 0) + (1-ε) * u j + (δ+ε) * ((N i j : ℂ) * u j) := by
          intro j; split_ifs <;> push_cast <;> ring
        rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp
      rw [e] at this
      linear_combination -this
    refine hpert (τf ε) (bf ε) hτ0 hτ hb hb0 ((z - ε)/((δ+ε : ℝ):ℂ)) u (-((1-ε : ℝ):ℂ)/((δ+ε : ℝ):ℂ) * ∑ j, u j) ?_ hu ?_ ?_
    · rw [Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, div_le_iff₀ hsd]
      nlinarith [hbe]
    · intro i
      have := hrow i
      field_simp
      push_cast
      linear_combination this
    · have : ((τf ε : ℝ):ℂ) * ((1-ε : ℝ):ℂ) = ((δ+ε : ℝ):ℂ) := by exact_mod_cast hτe
      field_simp
      linear_combination (-(∑ j, u j)) * this
  · intro s hs; exact hBad ε h0 h1 hnb s hs
end CTLN
