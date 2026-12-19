import Mathlib
import Target

private def A16D.Sym0 (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {H | H.transpose = H ∧ Matrix.trace H = 0}
  add_mem' := by
    rintro A B ⟨hAs, hAt⟩ ⟨hBs, hBt⟩
    exact ⟨by simp [Matrix.transpose_add, hAs, hBs], by simp [Matrix.trace_add, hAt, hBt]⟩
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  smul_mem' := by
    rintro c A ⟨hAs, hAt⟩
    exact ⟨by simp [Matrix.transpose_smul, hAs], by simp [Matrix.trace_smul, hAt]⟩

private def A16D.Sym (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {H | H.transpose = H}
  add_mem' := by
    rintro A B hA hB
    change A.transpose = A at hA; change B.transpose = B at hB
    show (A + B).transpose = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' := by
    rintro c A hA
    change A.transpose = A at hA
    show (c • A).transpose = c • A; rw [Matrix.transpose_smul, hA]

private def A16D.symEquiv (d : ℕ) :
    A16D.Sym d ≃ₗ[ℝ] ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) where
  toFun H p := H.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨Matrix.of fun a b =>
      if h : a ≤ b then v ⟨(a, b), h⟩ else v ⟨(b, a), le_of_not_ge h⟩, by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h1 : b ≤ a
    · by_cases h2 : a ≤ b
      · have hab : a = b := le_antisymm h2 h1
        subst hab; simp
      · simp [h1, h2]
    · have h2 : a ≤ b := le_of_not_ge h1
      simp [h1, h2]⟩
  left_inv H := by
    ext a b
    change (if h : a ≤ b then H.val a b else H.val b a) = H.val a b
    split_ifs with h
    · rfl
    · exact congrFun (congrFun H.prop a) b
  right_inv v := by
    ext ⟨⟨a, b⟩, hab⟩
    change (if h : a ≤ b then v ⟨(a, b), h⟩ else v ⟨(b, a), le_of_not_ge h⟩) = v ⟨(a, b), hab⟩
    simp [hab]

private lemma A16D.card_upper_tri (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  have h1 : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} =
      (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card := by
    rw [Fintype.card_subtype]
  rw [h1]

  have hdouble : 2 * (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card =
      d * (d + 1) := by
    have hle := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d × Fin d)))
      (p := fun p => p.1 ≤ p.2)
    have hgt : (Finset.univ.filter (fun p : Fin d × Fin d => ¬ p.1 ≤ p.2)).card =
        (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢; exact hp
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢; exact hp, rfl⟩
    have hdiag : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card =
        (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2)).card + d := by
      have hdisj : Disjoint
          (Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2))
          (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact ne_of_lt hp1 hp2
      have hunion : Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2) =
          Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2) ∪
          Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2) := by
        ext p; simp [le_iff_lt_or_eq]
      have hcard_eq : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card = d := by
        have : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 = p.2)).card =
            (Finset.univ : Finset (Fin d)).card := by
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p1 hp1 p2 hp2 h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Prod.ext h (hp1.symm.trans (h.trans hp2))
          · intro a _; exact ⟨(a, a), by simp, rfl⟩
        simpa using this
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]
    have hcard_univ : (Finset.univ : Finset (Fin d × Fin d)).card = d * d := by
      simp
    rw [hcard_univ, hgt] at hle
    nlinarith
  omega

private lemma A16D.finrank_sym0 (d : ℕ) (hd : 2 ≤ d) :
    Module.finrank ℝ (A16D.Sym0 d) = d * (d + 1) / 2 - 1 := by
  have hsym : Module.finrank ℝ (A16D.Sym d) = d * (d + 1) / 2 := by
    rw [(A16D.symEquiv d).finrank_eq, Module.finrank_pi, A16D.card_upper_tri]
  let trMap : A16D.Sym d →ₗ[ℝ] ℝ :=
    { toFun := fun H => Matrix.trace H.val
      map_add' := fun A B => Matrix.trace_add A.val B.val
      map_smul' := fun c A => by change Matrix.trace (c • A.val) = c * Matrix.trace A.val; rw [Matrix.trace_smul, smul_eq_mul] }
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨⟨(r / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ), by show ((r / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)).transpose = _; rw [Matrix.transpose_smul, Matrix.transpose_one]⟩, ?_⟩
    change Matrix.trace ((r / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)) = r
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  have hrn := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hsurj, finrank_top, Module.finrank_self, hsym] at hrn
  have heq : A16D.Sym0 d ≃ₗ[ℝ] LinearMap.ker trMap :=
    { toFun := fun H => ⟨⟨H.val, H.prop.1⟩, H.prop.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun H => ⟨H.val.val, ⟨H.val.prop, H.prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [heq.finrank_eq]
  omega

private def A16D.frob {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, A a b * B a b

private lemma A16D.frob_self_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (h : A16D.frob A A = 0) : A = 0 := by
  ext a b
  unfold A16D.frob at h
  have hnonneg : ∀ x ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ∑ y : Fin d, A x y * A x y := by
    intro x _
    exact Finset.sum_nonneg fun y _ => mul_self_nonneg (A x y)
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h a (Finset.mem_univ a)
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (A a y)).mp hrow b (Finset.mem_univ b)
  exact mul_self_eq_zero.mp hentry

private def A16D.probeR {d : ℕ} (ψ : RealChannelCalibration.PureMaximizer d) : A16D.Sym0 d :=
  ⟨Matrix.of fun a b => (ψ.val a).re * (ψ.val b).re - (ψ.val a).im * (ψ.val b).im,
   ⟨by ext a b; simp [Matrix.transpose_apply]; ring,
    by
      have h0 := congrArg Complex.re ψ.prop.2
      simp only [Complex.re_sum, Complex.mul_re, Complex.zero_re] at h0
      unfold Matrix.trace Matrix.diag
      simpa using h0⟩⟩

private def A16D.probeI {d : ℕ} (ψ : RealChannelCalibration.PureMaximizer d) : A16D.Sym0 d :=
  ⟨Matrix.of fun a b => (ψ.val a).re * (ψ.val b).im + (ψ.val a).im * (ψ.val b).re,
   ⟨by ext a b; simp [Matrix.transpose_apply]; ring,
    by
      have h0 := congrArg Complex.im ψ.prop.2
      simp only [Complex.im_sum, Complex.mul_im, Complex.zero_im] at h0
      unfold Matrix.trace Matrix.diag
      simpa using h0⟩⟩

private lemma A16D.quad_eq_frob {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (ψ : RealChannelCalibration.PureMaximizer d) :
    (∑ a : Fin d, ∑ b : Fin d, (H a b : ℂ) * ψ.val a * ψ.val b) =
      (A16D.frob H (A16D.probeR ψ).val : ℂ) + Complex.I * (A16D.frob H (A16D.probeI ψ).val : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero,
      A16D.frob, A16D.probeR, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  · simp only [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, add_zero, zero_add,
      Complex.mul_re, A16D.frob, A16D.probeI, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

private lemma A16D.kraus_quad {d e : ℕ} (Ki Kj : Matrix (Fin e) (Fin d) ℝ)
    (ψ : RealChannelCalibration.PureMaximizer d) :
    (∑ c : Fin e, RealChannelCalibration.krausImage Ki ψ.val c *
      RealChannelCalibration.krausImage Kj ψ.val c) =
    ∑ a : Fin d, ∑ b : Fin d,
      ((((Ki.transpose * Kj + Kj.transpose * Ki) a b) / 2 : ℝ) : ℂ) * ψ.val a * ψ.val b := by
  have h1 : (∑ c : Fin e, RealChannelCalibration.krausImage Ki ψ.val c *
      RealChannelCalibration.krausImage Kj ψ.val c) =
      ∑ a : Fin d, ∑ b : Fin d, (((Ki.transpose * Kj) a b : ℝ) : ℂ) * ψ.val a * ψ.val b := by
    unfold RealChannelCalibration.krausImage
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have h2 : (∑ a : Fin d, ∑ b : Fin d, (((Ki.transpose * Kj) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) =
      ∑ a : Fin d, ∑ b : Fin d, (((Kj.transpose * Ki) a b : ℝ) : ℂ) * ψ.val a * ψ.val b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have htr : (Kj.transpose * Ki) a b = (Ki.transpose * Kj) b a := by
      simp [Matrix.mul_apply, mul_comm]
    rw [htr]; ring
  rw [h1]
  have h3 : (2 : ℂ) * (∑ a : Fin d, ∑ b : Fin d, (((Ki.transpose * Kj) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) =
      (2 : ℂ) * (∑ a : Fin d, ∑ b : Fin d,
        ((((Ki.transpose * Kj + Kj.transpose * Ki) a b) / 2 : ℝ) : ℂ) * ψ.val a * ψ.val b) := by
    calc (2 : ℂ) * (∑ a : Fin d, ∑ b : Fin d, (((Ki.transpose * Kj) a b : ℝ) : ℂ) * ψ.val a * ψ.val b)
        = (∑ a : Fin d, ∑ b : Fin d, (((Ki.transpose * Kj) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) +
          (∑ a : Fin d, ∑ b : Fin d, (((Kj.transpose * Ki) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) := by
            rw [← h2]; ring
      _ = ∑ a : Fin d, ∑ b : Fin d,
            ((((Ki.transpose * Kj) a b : ℝ) : ℂ) * ψ.val a * ψ.val b +
             (((Kj.transpose * Ki) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = (2 : ℂ) * (∑ a : Fin d, ∑ b : Fin d,
            ((((Ki.transpose * Kj + Kj.transpose * Ki) a b) / 2 : ℝ) : ℂ) * ψ.val a * ψ.val b) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            simp only [Matrix.add_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
            ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h3

private lemma A16D.quad_id {d : ℕ} (ψ : RealChannelCalibration.PureMaximizer d) :
    (∑ a : Fin d, ∑ b : Fin d, (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) = 0 := by
  have h1 : ∀ a : Fin d, (∑ b : Fin d, (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) =
      ψ.val a * ψ.val a := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [Matrix.one_apply]
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  simp_rw [h1]
  exact ψ.prop.2

private noncomputable def A16D.mkPure {d : ℕ} (u v : Fin d → ℝ)
    (hu : ∑ a, u a * u a = 1) (hv : ∑ a, v a * v a = 1) (huv : ∑ a, u a * v a = 0) :
    RealChannelCalibration.PureMaximizer d :=
  ⟨fun a => ((u a : ℂ) + Complex.I * (v a : ℂ)) / (Real.sqrt 2 : ℂ),
   ⟨by
      have hsq : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hterm : ∀ a : Fin d,
          Complex.normSq (((u a : ℂ) + Complex.I * (v a : ℂ)) / (Real.sqrt 2 : ℂ)) =
            (u a * u a + v a * v a) / 2 := by
        intro a
        rw [map_div₀, Complex.normSq_ofReal]
        have hnum : Complex.normSq ((u a : ℂ) + Complex.I * (v a : ℂ)) = u a * u a + v a * v a := by
          simp [Complex.normSq_apply]
        rw [hnum, show Real.sqrt 2 * Real.sqrt 2 = 2 by nlinarith [hsq]]
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, hu, hv]
      norm_num,
    by
      have hterm : ∀ a : Fin d,
          (((u a : ℂ) + Complex.I * (v a : ℂ)) / (Real.sqrt 2 : ℂ)) *
          (((u a : ℂ) + Complex.I * (v a : ℂ)) / (Real.sqrt 2 : ℂ)) =
          (((u a * u a - v a * v a : ℝ) : ℂ) + Complex.I * ((2 * (u a * v a) : ℝ) : ℂ)) / (2 : ℂ) := by
        intro a
        have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
          exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
        field_simp [hne]
        rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by rw [sq]; exact hsq]
        push_cast
        ring_nf
        rw [Complex.I_sq]; ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hre : (∑ a : Fin d, ((u a * u a - v a * v a : ℝ) : ℂ)) = 0 := by
        rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, hu, hv, sub_self, Complex.ofReal_zero]
      have him : (∑ a : Fin d, ((2 * (u a * v a) : ℝ) : ℂ)) = 0 := by
        rw [← Complex.ofReal_sum, ← Finset.mul_sum, huv, mul_zero, Complex.ofReal_zero]
      rw [hre, him]; simp⟩⟩

private lemma A16D.frob_mkPure {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin d → ℝ) (hu : ∑ a, u a * u a = 1) (hv : ∑ a, v a * v a = 1)
    (huv : ∑ a, u a * v a = 0) :
    A16D.frob H (A16D.probeR (A16D.mkPure u v hu hv huv)).val =
      (∑ a, ∑ b, H a b * (u a * u b - v a * v b)) / 2 ∧
    A16D.frob H (A16D.probeI (A16D.mkPure u v hu hv huv)).val =
      (∑ a, ∑ b, H a b * (u a * v b + v a * u b)) / 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hre : ∀ a, ((A16D.mkPure u v hu hv huv).val a).re = u a / Real.sqrt 2 := by
    intro a; simp [A16D.mkPure, Complex.div_ofReal_re]
  have him : ∀ a, ((A16D.mkPure u v hu hv huv).val a).im = v a / Real.sqrt 2 := by
    intro a; simp [A16D.mkPure, Complex.div_ofReal_im]
  constructor
  · unfold A16D.frob A16D.probeR
    simp only [Matrix.of_apply, hre, him]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num)]; ring
  · unfold A16D.frob A16D.probeI
    simp only [Matrix.of_apply, hre, him]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]
    rw [Real.sq_sqrt (by norm_num)]; ring

private lemma A16D.spectral_decomp {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hsym : H.transpose = H) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      H = U * Matrix.diagonal lam * U.transpose ∧
      ∑ k : Fin d, lam k = Matrix.trace H := by
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym
  let U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  refine ⟨U, hH.eigenvalues, ?_, ?_, ?_, ?_⟩
  · have := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop)
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  · have hsp := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hsp
  · simpa using hH.trace_eq_sum_eigenvalues.symm

-- Helper: lower bound when 2 * n < D
private lemma A16D.lower_bound {d e n : ℕ} (hd : 2 ≤ d) (he : 2 * d - 2 ≤ e)
    (probes : Fin n → RealChannelCalibration.PureMaximizer d)
    (hcert : RealChannelCalibration.Certifies e probes) :
    (d * (d + 1) / 2 - 1 + 1) / 2 ≤ n := by
  by_contra hlt
  push_neg at hlt
  have h2n : 2 * n < Module.finrank ℝ (A16D.Sym0 d) := by
    rw [A16D.finrank_sym0 d hd]; omega
  let Φ : A16D.Sym0 d →ₗ[ℝ] (Fin n × Fin 2 → ℝ) :=
    { toFun := fun H p =>
        if p.2 = 0 then A16D.frob H.val (A16D.probeR (probes p.1)).val
        else A16D.frob H.val (A16D.probeI (probes p.1)).val
      map_add' := fun A B => by
        ext p; by_cases hp : p.2 = 0 <;> simp [hp, A16D.frob, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A => by
        ext p; by_cases hp : p.2 = 0 <;> simp [hp, A16D.frob, Finset.mul_sum, mul_assoc] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrg : Module.finrank ℝ (LinearMap.range Φ) ≤ 2 * n := by
      calc Module.finrank ℝ (LinearMap.range Φ)
          ≤ Module.finrank ℝ (Fin n × Fin 2 → ℝ) := Submodule.finrank_le _
        _ = 2 * n := by simp [Fintype.card_prod, mul_comm]
    omega
  have hker_nontriv : ∃ H : A16D.Sym0 d, H ≠ 0 ∧ Φ H = 0 := by
    have hne : (LinearMap.ker Φ : Submodule ℝ (A16D.Sym0 d)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨H, hHker, hHne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨H, hHne, hHker⟩
  obtain ⟨H, hHne, hHker⟩ := hker_nontriv
  have hHval_ne : H.val ≠ 0 := fun h => hHne (Subtype.ext h)
  obtain ⟨U, lam, hUtU, hUUt, hHspec, htr_lam⟩ := A16D.spectral_decomp H.prop.1
  rw [H.prop.2] at htr_lam
  have hne_univ : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ lam hne_univ
  obtain ⟨kMin, _, hkMin⟩ := Finset.exists_min_image Finset.univ lam hne_univ
  have hlam_ne : ∃ k : Fin d, lam k ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hHval_ne
    rw [hHspec]
    have hdiag : Matrix.diagonal lam = 0 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab, hall]
    simp [hdiag]
  have hmax_pos : 0 < lam kMax := by
    by_contra hle
    push_neg at hle
    obtain ⟨k0, hk0⟩ := hlam_ne
    have hneg : lam k0 < 0 := lt_of_le_of_ne (le_trans (hkMax k0 (Finset.mem_univ _)) hle) hk0
    have hsum_neg : ∑ k : Fin d, lam k < 0 := by
      simpa using Finset.sum_lt_sum (fun k _ => le_trans (hkMax k (Finset.mem_univ _)) hle)
        ⟨k0, Finset.mem_univ _, hneg⟩
    linarith
  have hmin_neg : lam kMin < 0 := by
    by_contra hge
    push_neg at hge
    obtain ⟨k0, hk0⟩ := hlam_ne
    have hpos : 0 < lam k0 := lt_of_le_of_ne (le_trans hge (hkMin k0 (Finset.mem_univ _))) (Ne.symm hk0)
    have hsum_pos : 0 < ∑ k : Fin d, lam k := by
      simpa using Finset.sum_lt_sum (fun k _ => le_trans hge (hkMin k (Finset.mem_univ _)))
        ⟨k0, Finset.mem_univ _, hpos⟩
    linarith
  have hspan_pos : 0 < lam kMax - lam kMin := by linarith
  have hk_ne : kMax ≠ kMin := by intro h; rw [h] at hmax_pos; linarith
  let a : Fin d → ℝ := fun k => (lam k - lam kMin) / (lam kMax - lam kMin)
  let b : Fin d → ℝ := fun k => (lam kMax - lam k) / (lam kMax - lam kMin)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k =>
    div_nonneg (sub_nonneg.mpr (hkMin k (Finset.mem_univ _))) (le_of_lt hspan_pos)
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k =>
    div_nonneg (sub_nonneg.mpr (hkMax k (Finset.mem_univ _))) (le_of_lt hspan_pos)
  have hab_sum : ∀ k, a k + b k = 1 := fun k => by
    dsimp only [a, b]; field_simp [ne_of_gt hspan_pos]; ring
  have ha_min : a kMin = 0 := by simp [a]
  have hb_max : b kMax = 0 := by simp [b]
  have ha_max : a kMax = 1 := by dsimp only [a]; exact div_self (ne_of_gt hspan_pos)
  -- Bijection Fin (d - 1) -> Fin d missing a given k0
  let skip (k0 : Fin d) (j : ℕ) (hj : j < d - 1) : Fin d :=
    if h : j < k0.val then ⟨j, by omega⟩ else ⟨j + 1, by omega⟩
  let K : Fin 2 → Matrix (Fin e) (Fin d) ℝ := fun i =>
    if i = 0 then
      Matrix.of fun c x =>
        if hc : c.val < d - 1 then Real.sqrt (a (skip kMin c.val hc)) * U x (skip kMin c.val hc)
        else 0
    else
      Matrix.of fun c x =>
        if hc : d - 1 ≤ c.val ∧ c.val < 2 * d - 2 then
          Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) *
            U x (skip kMax (c.val - (d - 1)) (by omega))
        else 0
  have hsum_skip : ∀ (k0 : Fin d) (f : Fin d → ℝ), f k0 = 0 →
      (∑ j : Fin (d - 1), f (skip k0 j.val j.isLt)) = ∑ k : Fin d, f k := by
    intro k0 f hf0
    have h1 : (∑ k : Fin d, f k) = ∑ k ∈ Finset.univ.erase k0, f k := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k0), hf0, sub_zero]
    rw [h1]
    refine Finset.sum_bij (fun j _ => skip k0 j.val j.isLt) ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      dsimp only [skip]
      split_ifs with h <;> intro heq
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
    · intro j1 _ j2 _ heq
      dsimp only [skip] at heq
      split_ifs at heq with h1 h2
      · have := congrArg Fin.val heq; dsimp at this; exact Fin.ext this
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; omega
      · have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_erase] at hk
      by_cases hlt : k.val < k0.val
      · refine ⟨⟨k.val, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only [skip]; simp [hlt]
      · have hgt : k0.val < k.val := by
          have hne : k.val ≠ k0.val := fun h => hk.1 (Fin.ext h)
          omega
        refine ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only [skip]
        have hnot : ¬ (k.val - 1 < k0.val) := by omega
        simp [hnot]; omega
    · intro _ _; rfl
  have hK00 : ∀ x y : Fin d, ((K 0).transpose * K 0) x y = ∑ k : Fin d, a k * U x k * U y k := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, ↓reduceIte, Matrix.of_apply]
    have hsplit : (∑ c : Fin e,
        (if hc : c.val < d - 1 then Real.sqrt (a (skip kMin c.val hc)) * U x (skip kMin c.val hc) else 0) *
        (if hc : c.val < d - 1 then Real.sqrt (a (skip kMin c.val hc)) * U y (skip kMin c.val hc) else 0)) =
        ∑ j : Fin (d - 1), a (skip kMin j.val j.isLt) * U x (skip kMin j.val j.isLt) * U y (skip kMin j.val j.isLt) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin e => c.val < d - 1)]
      have hzero : (∑ c ∈ Finset.univ.filter (fun c : Fin e => ¬ c.val < d - 1),
          (if hc : c.val < d - 1 then Real.sqrt (a (skip kMin c.val hc)) * U x (skip kMin c.val hc) else 0) *
          (if hc : c.val < d - 1 then Real.sqrt (a (skip kMin c.val hc)) * U y (skip kMin c.val hc) else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [dif_neg hc]; simp
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c1 _ c2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
      · intro c hc
        have hlt : c.val < d - 1 := (Finset.mem_filter.mp hc).2
        simp only [dif_pos hlt]
        have hsq : Real.sqrt (a (skip kMin c.val hlt)) * Real.sqrt (a (skip kMin c.val hlt)) =
            a (skip kMin c.val hlt) := Real.mul_self_sqrt (ha_nonneg _)
        calc Real.sqrt (a (skip kMin c.val hlt)) * U x (skip kMin c.val hlt) *
              (Real.sqrt (a (skip kMin c.val hlt)) * U y (skip kMin c.val hlt))
            = (Real.sqrt (a (skip kMin c.val hlt)) * Real.sqrt (a (skip kMin c.val hlt))) *
              U x (skip kMin c.val hlt) * U y (skip kMin c.val hlt) := by ring
          _ = a (skip kMin c.val hlt) * U x (skip kMin c.val hlt) * U y (skip kMin c.val hlt) := by rw [hsq]
    rw [hsplit]
    exact hsum_skip kMin (fun k => a k * U x k * U y k) (by simp [ha_min])
  have hK11 : ∀ x y : Fin d, ((K 1).transpose * K 1) x y = ∑ k : Fin d, b k * U x k * U y k := by
    intro x y
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, if_neg h10, Matrix.of_apply]
    have hsplit : (∑ c : Fin e,
        (if hc : d - 1 ≤ c.val ∧ c.val < 2 * d - 2 then
          Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) * U x (skip kMax (c.val - (d - 1)) (by omega)) else 0) *
        (if hc : d - 1 ≤ c.val ∧ c.val < 2 * d - 2 then
          Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) * U y (skip kMax (c.val - (d - 1)) (by omega)) else 0)) =
        ∑ j : Fin (d - 1), b (skip kMax j.val j.isLt) * U x (skip kMax j.val j.isLt) * U y (skip kMax j.val j.isLt) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin e => d - 1 ≤ c.val ∧ c.val < 2 * d - 2)]
      have hzero : (∑ c ∈ Finset.univ.filter (fun c : Fin e => ¬ (d - 1 ≤ c.val ∧ c.val < 2 * d - 2)),
          (if hc : d - 1 ≤ c.val ∧ c.val < 2 * d - 2 then
            Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) * U x (skip kMax (c.val - (d - 1)) (by omega)) else 0) *
          (if hc : d - 1 ≤ c.val ∧ c.val < 2 * d - 2 then
            Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) * U y (skip kMax (c.val - (d - 1)) (by omega)) else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [dif_neg hc]; simp
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun c hc => ⟨c.val - (d - 1), by have := (Finset.mem_filter.mp hc).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c1 hc1 c2 hc2 h
        have h1 := (Finset.mem_filter.mp hc1).2
        have h2 := (Finset.mem_filter.mp hc2).2
        have hv := congrArg Fin.val h
        dsimp at hv
        apply Fin.ext; omega
      · intro j _
        refine ⟨⟨d - 1 + j.val, by omega⟩, by simp; omega, ?_⟩
        apply Fin.ext; dsimp; omega
      · intro c hc
        have hlt : d - 1 ≤ c.val ∧ c.val < 2 * d - 2 := (Finset.mem_filter.mp hc).2
        simp only [dif_pos hlt]
        have hsq : Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) *
            Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) =
            b (skip kMax (c.val - (d - 1)) (by omega)) := Real.mul_self_sqrt (hb_nonneg _)
        calc Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) * U x (skip kMax (c.val - (d - 1)) (by omega)) *
              (Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) * U y (skip kMax (c.val - (d - 1)) (by omega)))
            = (Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega))) *
                Real.sqrt (b (skip kMax (c.val - (d - 1)) (by omega)))) *
              U x (skip kMax (c.val - (d - 1)) (by omega)) * U y (skip kMax (c.val - (d - 1)) (by omega)) := by ring
          _ = b (skip kMax (c.val - (d - 1)) (by omega)) * U x (skip kMax (c.val - (d - 1)) (by omega)) *
              U y (skip kMax (c.val - (d - 1)) (by omega)) := by rw [hsq]
    rw [hsplit]
    exact hsum_skip kMax (fun k => b k * U x k * U y k) (by simp [hb_max])
  have hK01 : (K 0).transpose * K 1 = 0 := by
    ext x y
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, ↓reduceIte, if_neg h10,
      Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro c _
    by_cases hc : c.val < d - 1
    · have hc2 : ¬ (d - 1 ≤ c.val ∧ c.val < 2 * d - 2) := by omega
      rw [dif_pos hc, dif_neg hc2]; simp
    · rw [dif_neg hc]; simp
  have hK10 : (K 1).transpose * K 0 = 0 := by
    ext x y
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.mul_apply, Matrix.transpose_apply, K, ↓reduceIte, if_neg h10,
      Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro c _
    by_cases hc : c.val < d - 1
    · have hc2 : ¬ (d - 1 ≤ c.val ∧ c.val < 2 * d - 2) := by omega
      rw [dif_pos hc, dif_neg hc2]; simp
    · rw [dif_neg hc]; simp
  have hH_entry : ∀ x y : Fin d, H.val x y = ∑ k : Fin d, lam k * U x k * U y k := by
    intro x y
    have hxy := congrFun (congrFun hHspec x) y
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply] at hxy
    rw [hxy]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (∑ j : Fin d, U x j * (if j = k then lam j else 0)) = U x k * lam k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hk]; ring
  have hUUt_entry : ∀ x y : Fin d, (∑ k : Fin d, U x k * U y k) = if x = y then 1 else 0 := by
    intro x y
    have hxy := congrFun (congrFun hUUt x) y
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hxy
  have hTP : RealChannelCalibration.TracePreserving K := by
    intro x y
    rw [Fin.sum_univ_two]
    have h0 : (∑ c : Fin e, K 0 c x * K 0 c y) = ((K 0).transpose * K 0) x y := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    have h1 : (∑ c : Fin e, K 1 c x * K 1 c y) = ((K 1).transpose * K 1) x y := by
      simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [h0, h1, hK00, hK11, ← Finset.sum_add_distrib]
    have hsum : (∑ k : Fin d, (a k * U x k * U y k + b k * U x k * U y k)) =
        ∑ k : Fin d, U x k * U y k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have := hab_sum k
      calc a k * U x k * U y k + b k * U x k * U y k = (a k + b k) * (U x k * U y k) := by ring
        _ = 1 * (U x k * U y k) := by rw [this]
        _ = U x k * U y k := one_mul _
    rw [hsum, hUUt_entry]
  have hK00_eq : (K 0).transpose * K 0 = (lam kMax - lam kMin)⁻¹ • (H.val - lam kMin • 1) := by
    ext x y
    rw [hK00]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hH_entry,
      ← hUUt_entry x y]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a]; field_simp [ne_of_gt hspan_pos]
  have hK11_eq : (K 1).transpose * K 1 = (lam kMax - lam kMin)⁻¹ • (lam kMax • 1 - H.val) := by
    ext x y
    rw [hK11]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, hH_entry,
      ← hUUt_entry x y]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [b]; field_simp [ne_of_gt hspan_pos]
  have hprobes_freeze : ∀ p : Fin n, RealChannelCalibration.FreezesMaximum K (probes p) := by
    intro p i j
    have hH0 : (∑ x : Fin d, ∑ y : Fin d, (H.val x y : ℂ) * (probes p).val x * (probes p).val y) = 0 := by
      rw [A16D.quad_eq_frob]
      have hR : A16D.frob H.val (A16D.probeR (probes p)).val = 0 := by
        have := congrFun hHker (p, 0); simpa [Φ] using this
      have hI : A16D.frob H.val (A16D.probeI (probes p)).val = 0 := by
        have := congrFun hHker (p, 1); simpa [Φ] using this
      rw [hR, hI]; simp
    have h10 := A16D.quad_id (probes p)
    rw [A16D.kraus_quad]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have hM : ((K 0).transpose * K 0 + (K 0).transpose * K 0) =
          (2 * (lam kMax - lam kMin)⁻¹) • (H.val - lam kMin • 1) := by
        rw [hK00_eq, ← two_smul ℝ, smul_smul]
      rw [hM]
      have hsimp : ∀ x y : Fin d,
          ((((2 * (lam kMax - lam kMin)⁻¹) • (H.val - lam kMin • (1 : Matrix (Fin d) (Fin d) ℝ))) x y / 2 : ℝ) : ℂ) *
            (probes p).val x * (probes p).val y =
          ((lam kMax - lam kMin)⁻¹ : ℂ) * ((H.val x y : ℂ) * (probes p).val x * (probes p).val y -
            (lam kMin : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y) := by
        intro x y
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        push_cast; ring
      simp_rw [hsimp, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h10' : (∑ x : Fin d, ∑ y : Fin d,
          (lam kMin : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y) = 0 := by
        have : ∀ x y : Fin d,
            (lam kMin : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y =
            (lam kMin : ℂ) * ((((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y) := by
          intro x y; ring
        simp_rw [this, ← Finset.mul_sum]; rw [h10, mul_zero]
      rw [hH0, h10']; simp
    · simp [hK01, hK10]
    · simp [hK01, hK10]
    · have hM : ((K 1).transpose * K 1 + (K 1).transpose * K 1) =
          (2 * (lam kMax - lam kMin)⁻¹) • (lam kMax • 1 - H.val) := by
        rw [hK11_eq, ← two_smul ℝ, smul_smul]
      rw [hM]
      have hsimp : ∀ x y : Fin d,
          ((((2 * (lam kMax - lam kMin)⁻¹) • (lam kMax • (1 : Matrix (Fin d) (Fin d) ℝ) - H.val)) x y / 2 : ℝ) : ℂ) *
            (probes p).val x * (probes p).val y =
          ((lam kMax - lam kMin)⁻¹ : ℂ) * ((lam kMax : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) *
            (probes p).val x * (probes p).val y - (H.val x y : ℂ) * (probes p).val x * (probes p).val y) := by
        intro x y
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        push_cast; ring
      simp_rw [hsimp, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have h10' : (∑ x : Fin d, ∑ y : Fin d,
          (lam kMax : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y) = 0 := by
        have : ∀ x y : Fin d,
            (lam kMax : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y =
            (lam kMax : ℂ) * ((((1 : Matrix (Fin d) (Fin d) ℝ) x y : ℝ) : ℂ) * (probes p).val x * (probes p).val y) := by
          intro x y; ring
        simp_rw [this, ← Finset.mul_sum]; rw [h10, mul_zero]
      rw [hH0, h10']; simp
  -- Build counterexample PureMaximizer ψ = (U _ kMax + i U _ kMin) / √2
  have hcol : ∀ k l : Fin d, (∑ x : Fin d, U x k * U x l) = if k = l then 1 else 0 := by
    intro k l
    have hkl := congrFun (congrFun hUtU k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hkl
  let ψ := A16D.mkPure (fun x => U x kMax) (fun x => U x kMin)
    (by simpa using hcol kMax kMax)
    (by simpa using hcol kMin kMin)
    (by simpa [hk_ne] using hcol kMax kMin)
  have hfreeze := hcert 2 K hTP hprobes_freeze ψ 0 0
  rw [A16D.kraus_quad] at hfreeze
  have hsym00 : (K 0).transpose * K 0 + (K 0).transpose * K 0 = (2 : ℝ) • ((K 0).transpose * K 0) := by
    rw [two_smul]
  rw [hsym00] at hfreeze
  have hdiv : ∀ x y : Fin d, (((((2 : ℝ) • ((K 0).transpose * K 0)) x y) / 2 : ℝ) : ℂ) =
      (((K 0).transpose * K 0) x y : ℂ) := by
    intro x y; simp [Matrix.smul_apply]
  simp_rw [hdiv] at hfreeze
  rw [A16D.quad_eq_frob] at hfreeze
  have hre0 := congrArg Complex.re hfreeze
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, Complex.zero_re] at hre0
  have hfR := (A16D.frob_mkPure ((K 0).transpose * K 0) (fun x => U x kMax) (fun x => U x kMin)
    (by simpa using hcol kMax kMax) (by simpa using hcol kMin kMin)
    (by simpa [hk_ne] using hcol kMax kMin)).1
  rw [hfR] at hre0
  -- Evaluate ∑ x y, ((K 0)^T K 0) x y * (U x kMax * U y kMax - U x kMin * U y kMin) = a kMax - a kMin = 1
  have heval : ∀ r : Fin d, (∑ x : Fin d, ∑ y : Fin d, ((K 0).transpose * K 0) x y * (U x r * U y r)) = a r := by
    intro r
    simp_rw [hK00, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : (∑ x : Fin d, ∑ k : Fin d, ∑ y : Fin d, a k * U x k * U y k * (U x r * U y r)) =
        ∑ k : Fin d, a k * ((∑ x : Fin d, U x k * U x r) * (∑ y : Fin d, U y k * U y r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    -- First swap y and k inside the inner sum
    have hinner : ∀ x : Fin d,
        (∑ y : Fin d, ∑ k : Fin d, a k * U x k * U y k * (U x r * U y r)) =
        ∑ k : Fin d, ∑ y : Fin d, a k * U x k * U y k * (U x r * U y r) := fun x => Finset.sum_comm
    have h0 : (∑ y : Fin d, ∑ x : Fin d, ∑ k : Fin d, a k * U x k * U y k * (U x r * U y r)) =
        ∑ x : Fin d, ∑ k : Fin d, ∑ y : Fin d, a k * U x k * U y k * (U x r * U y r) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => hinner x
    rw [h0, hswap]
    rw [Finset.sum_eq_single r]
    · simp [hcol r r]
    · intro k _ hk; simp [hcol k r, hk]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hsub_eval : (∑ x : Fin d, ∑ y : Fin d, ((K 0).transpose * K 0) x y *
      (U x kMax * U y kMax - U x kMin * U y kMin)) = a kMax - a kMin := by
    have : ∀ x y : Fin d, ((K 0).transpose * K 0) x y * (U x kMax * U y kMax - U x kMin * U y kMin) =
        ((K 0).transpose * K 0) x y * (U x kMax * U y kMax) -
        ((K 0).transpose * K 0) x y * (U x kMin * U y kMin) := fun x y => by ring
    simp_rw [this, Finset.sum_sub_distrib]
    rw [heval kMax, heval kMin]
  rw [hsub_eval, ha_max, ha_min] at hre0
  norm_num at hre0

-- Helper: two linearly independent matrices in Sym0 cannot have proportional (frob H1, frob H2) on all PureMaximizer
private lemma A16D.exists_indep_probe {d : ℕ} (hd : 2 ≤ d)
    (H1 H2 : A16D.Sym0 d) (hH1 : H1 ≠ 0) (hnot : ∀ α : ℝ, H2 ≠ α • H1) :
    ∃ ψ : RealChannelCalibration.PureMaximizer d,
      A16D.frob H1.val (A16D.probeR ψ).val * A16D.frob H2.val (A16D.probeI ψ).val ≠
      A16D.frob H1.val (A16D.probeI ψ).val * A16D.frob H2.val (A16D.probeR ψ).val := by
  by_contra hall
  push_neg at hall
  obtain ⟨U, lam, hUtU, hUUt, hH1spec, htr1⟩ := A16D.spectral_decomp H1.prop.1
  rw [H1.prop.2] at htr1
  let M : Matrix (Fin d) (Fin d) ℝ := U.transpose * H2.val * U
  have hMsym : M.transpose = M := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, H2.prop.1, Matrix.mul_assoc]
  have hMtr : Matrix.trace M = 0 := by
    dsimp only [M]
    rw [Matrix.trace_mul_cycle, hUUt, Matrix.one_mul, H2.prop.2]
  have hcol : ∀ k l : Fin d, (∑ x : Fin d, U x k * U x l) = if k = l then 1 else 0 := by
    intro k l
    have hkl := congrFun (congrFun hUtU k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hkl
  -- Helper: evaluate quad form on U.mulVec u, U.mulVec v
  have hquad_U : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ),
      (∑ x : Fin d, ∑ y : Fin d, A x y * (U.mulVec u x * U.mulVec v y)) =
      ∑ a : Fin d, ∑ b : Fin d, (U.transpose * A * U) a b * (u a * v b) := by
    intro A u v
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    -- Reorder sums cleanly using Finset.sum_comm
    calc (∑ x : Fin d, ∑ y : Fin d, ∑ a : Fin d, ∑ b : Fin d, A x y * (U x a * u a * (U y b * v b)))
        = ∑ x : Fin d, ∑ a : Fin d, ∑ y : Fin d, ∑ b : Fin d, A x y * (U x a * u a * (U y b * v b)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ x : Fin d, ∑ y : Fin d, ∑ b : Fin d, A x y * (U x a * u a * (U y b * v b)) :=
            Finset.sum_comm
      _ = ∑ a : Fin d, ∑ x : Fin d, ∑ b : Fin d, ∑ y : Fin d, A x y * (U x a * u a * (U y b * v b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin d, ∑ y : Fin d, A x y * (U x a * u a * (U y b * v b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ y : Fin d, ∑ x : Fin d, U x a * A x y * U y b * (u a * v b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  have hU_dot : ∀ (u v : Fin d → ℝ),
      (∑ x : Fin d, U.mulVec u x * U.mulVec v x) = ∑ a : Fin d, u a * v a := by
    intro u v
    have h1 : (∑ x : Fin d, U.mulVec u x * U.mulVec v x) =
        ∑ x : Fin d, ∑ y : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) x y * (U.mulVec u x * U.mulVec v y) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Matrix.one_apply, Ne.symm hy]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [h1, hquad_U, Matrix.mul_one, hUtU]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Matrix.one_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hUtH1U : U.transpose * H1.val * U = Matrix.diagonal lam := by
    rw [hH1spec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.mul_assoc, hUtU, Matrix.mul_one]
  -- For any orthonormal u, v in R^d, the 2x2 det vanishes!
  have hdet0 : ∀ (u v : Fin d → ℝ),
      (∑ a, u a * u a = 1) → (∑ a, v a * v a = 1) → (∑ a, u a * v a = 0) →
      (∑ a, lam a * (u a * u a - v a * v a)) * (∑ a, ∑ b, M a b * (u a * v b + v a * u b)) =
      (∑ a, lam a * (u a * v a + v a * u a)) * (∑ a, ∑ b, M a b * (u a * u b - v a * v b)) := by
    intro u v hu hv huv
    let ψ := A16D.mkPure (U.mulVec u) (U.mulVec v)
      (by rw [hU_dot, hu]) (by rw [hU_dot, hv]) (by rw [hU_dot, huv])
    have hEq := hall ψ
    obtain ⟨h1R, h1I⟩ := A16D.frob_mkPure H1.val (U.mulVec u) (U.mulVec v)
      (by rw [hU_dot, hu]) (by rw [hU_dot, hv]) (by rw [hU_dot, huv])
    obtain ⟨h2R, h2I⟩ := A16D.frob_mkPure H2.val (U.mulVec u) (U.mulVec v)
      (by rw [hU_dot, hu]) (by rw [hU_dot, hv]) (by rw [hU_dot, huv])
    rw [h1R, h1I, h2R, h2I] at hEq
    have hR_simp : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        (∑ x : Fin d, ∑ y : Fin d, A x y * (U.mulVec u x * U.mulVec u y - U.mulVec v x * U.mulVec v y)) =
        ∑ a : Fin d, ∑ b : Fin d, (U.transpose * A * U) a b * (u a * u b - v a * v b) := by
      intro A
      simp_rw [mul_sub, Finset.sum_sub_distrib, hquad_U]
    have hI_simp : ∀ A : Matrix (Fin d) (Fin d) ℝ,
        (∑ x : Fin d, ∑ y : Fin d, A x y * (U.mulVec u x * U.mulVec v y + U.mulVec v x * U.mulVec u y)) =
        ∑ a : Fin d, ∑ b : Fin d, (U.transpose * A * U) a b * (u a * v b + v a * u b) := by
      intro A
      simp_rw [mul_add, Finset.sum_add_distrib, hquad_U]
    rw [hR_simp H1.val, hI_simp H1.val, hR_simp H2.val, hI_simp H2.val, hUtH1U] at hEq
    have hdiag_sum : ∀ f : Fin d → Fin d → ℝ,
        (∑ a : Fin d, ∑ b : Fin d, Matrix.diagonal lam a b * f a b) = ∑ a : Fin d, lam a * f a a := by
      intro f
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Matrix.diagonal, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hdiag_sum, hdiag_sum] at hEq
    change _ / 2 * (_ / 2) = _ / 2 * (_ / 2) at hEq
    linarith
  -- Step 1: λ a ≠ λ b → M a b = 0
  have hM_off_ne : ∀ a b : Fin d, lam a ≠ lam b → M a b = 0 := by
    intro a b hne
    have hab : a ≠ b := fun h => hne (congrArg lam h)
    let u : Fin d → ℝ := fun i => if i = a then 1 else 0
    let v : Fin d → ℝ := fun i => if i = b then 1 else 0
    have hu : ∑ i, u i * u i = 1 := by simp [u]
    have hv : ∑ i, v i * v i = 1 := by simp [v]
    have huv : ∑ i, u i * v i = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases hia : i = a <;> simp [u, v, hia, hab]
    have h := hdet0 u v hu hv huv
    have h1 : (∑ i : Fin d, lam i * (u i * u i - v i * v i)) = lam a - lam b := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      simp [u, v]
    have h2 : (∑ i : Fin d, lam i * (u i * v i + v i * u i)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      by_cases hia : i = a <;> simp [u, v, hia, hab]
    have h3 : (∑ i : Fin d, ∑ j : Fin d, M i j * (u i * v j + v i * u j)) = 2 * M a b := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hba : M b a = M a b := congrFun (congrFun hMsym a) b
      simp [u, v, hba]; ring
    rw [h1, h2, h3, zero_mul] at h
    have hsub_ne : lam a - lam b ≠ 0 := sub_ne_zero.mpr hne
    have h2m : 2 * M a b = 0 := (mul_eq_zero.mp h).resolve_left hsub_ne
    linarith
  -- Step 2: There exist a0, b0 with lam a0 ≠ lam b0
  have hex_ne : ∃ a0 b0 : Fin d, lam a0 ≠ lam b0 := by
    by_contra hall_eq
    push_neg at hall_eq
    have h0 : Fin d := ⟨0, by omega⟩
    have hsum : (∑ k : Fin d, lam k) = (d : ℝ) * lam h0 := by
      calc (∑ k : Fin d, lam k) = ∑ _k : Fin d, lam h0 :=
            Finset.sum_congr rfl fun k _ => hall_eq k h0
        _ = (d : ℝ) * lam h0 := by simp
    rw [htr1] at hsum
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam0 : lam h0 = 0 := by
      have : (d : ℝ) * lam h0 = 0 := hsum.symm
      exact (mul_eq_zero.mp this).resolve_left hd0
    have hall0 : ∀ k, lam k = 0 := fun k => (hall_eq k h0).trans hlam0
    apply hH1
    apply Subtype.ext
    rw [hH1spec]
    have hdiag : Matrix.diagonal lam = 0 := by
      ext a b; by_cases hab : a = b <;> simp [Matrix.diagonal, hab, hall0]
    simp [hdiag]
  -- Step 3: M a b = 0 for ALL a ≠ b
  have hM_off : ∀ a b : Fin d, a ≠ b → M a b = 0 := by
    intro a b hab
    by_cases hne : lam a ≠ lam b
    · exact hM_off_ne a b hne
    · push_neg at hne
      -- Pick c with lam c ≠ lam a (= lam b)
      obtain ⟨c, hc⟩ : ∃ c : Fin d, lam c ≠ lam a := by
        obtain ⟨a0, b0, h0⟩ := hex_ne
        by_cases h1 : lam a0 ≠ lam a
        · exact ⟨a0, h1⟩
        · push_neg at h1; exact ⟨b0, fun h2 => h0 (h1.trans h2.symm)⟩
      have hca : c ≠ a := fun h => hc (congrArg lam h)
      have hcb : c ≠ b := fun h => hc (by rw [h]; exact hne.symm)
      have hMcb : M c b = 0 := hM_off_ne c b (by rwa [← hne])
      let s2 := Real.sqrt 2
      have hs2_ne : s2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
      let u : Fin d → ℝ := fun i => (if i = a then 1 else 0) / s2 + (if i = c then 1 else 0) / s2
      let v : Fin d → ℝ := fun i => if i = b then 1 else 0
      have hu : ∑ i, u i * u i = 1 := by
        have hterm : ∀ i, u i * u i = (if i = a then 1 / 2 else 0) + (if i = c then 1 / 2 else 0) := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [u, Ne.symm hca]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
          · by_cases hic : i = c
            · subst hic; simp [u, hia]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
            · simp [u, hia, hic]
        simp_rw [hterm, Finset.sum_add_distrib]
        simp; norm_num
      have hv : ∑ i, v i * v i = 1 := by simp [v]
      have huv : ∑ i, u i * v i = 0 := by
        apply Finset.sum_eq_zero; intro i _
        by_cases hib : i = b
        · subst hib; simp [u, v, Ne.symm hab, Ne.symm hcb]
        · simp [v, hib]
      have h := hdet0 u v hu hv huv
      have h1 : (∑ i : Fin d, lam i * (u i * u i - v i * v i)) = (lam c - lam b) / 2 := by
        have hterm : ∀ i, lam i * (u i * u i - v i * v i) =
            (if i = a then lam a / 2 else 0) + (if i = c then lam c / 2 else 0) -
            (if i = b then lam b else 0) := by
          intro i
          by_cases hia : i = a
          · subst hia; simp [u, v, Ne.symm hca, hab]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
          · by_cases hic : i = c
            · subst hic; simp [u, v, hia, hcb]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
            · by_cases hib : i = b
              · subst hib; simp [u, v, hia, hic]
              · simp [u, v, hia, hic, hib]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp; linarith
      have h2 : (∑ i : Fin d, lam i * (u i * v i + v i * u i)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        by_cases hib : i = b
        · subst hib; simp [u, v, Ne.symm hab, Ne.symm hcb]
        · simp [v, hib]
      have h3 : (∑ i : Fin d, ∑ j : Fin d, M i j * (u i * v j + v i * u j)) =
          2 * (M a b + M c b) / s2 := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hba : M b a = M a b := congrFun (congrFun hMsym a) b
        have hbc : M b c = M c b := congrFun (congrFun hMsym c) b
        have hL : (∑ i : Fin d, ∑ j : Fin d, M i j * (u i * v j)) = (M a b + M c b) / s2 := by
          have : ∀ i : Fin d, (∑ j : Fin d, M i j * (u i * v j)) = M i b * u i := by
            intro i; simp [v]
          simp_rw [this]
          have : ∀ i : Fin d, M i b * u i =
              (if i = a then M a b / s2 else 0) + (if i = c then M c b / s2 else 0) := by
            intro i; by_cases hia : i = a <;> by_cases hic : i = c
            · exact absurd (hia.symm.trans hic) (Ne.symm hca)
            · subst hia; simp [u, hic]; ring
            · subst hic; simp [u, hia]; ring
            · simp [u, hia, hic]
          simp_rw [this, Finset.sum_add_distrib]; simp [add_div]
        have hR : (∑ i : Fin d, ∑ j : Fin d, M i j * (v i * u j)) = (M a b + M c b) / s2 := by
          rw [Finset.sum_comm]
          have : ∀ j : Fin d, (∑ i : Fin d, M i j * (v i * u j)) = M b j * u j := by
            intro j; simp [v]
          simp_rw [this]
          have : ∀ j : Fin d, M b j * u j =
              (if j = a then M a b / s2 else 0) + (if j = c then M c b / s2 else 0) := by
            intro j; by_cases hja : j = a <;> by_cases hjc : j = c
            · exact absurd (hja.symm.trans hjc) (Ne.symm hca)
            · subst hja; simp [u, hjc, hba]; ring
            · subst hjc; simp [u, hja, hbc]; ring
            · simp [u, hja, hjc]
          simp_rw [this, Finset.sum_add_distrib]; simp [add_div]
        rw [hL, hR]; ring
      rw [h1, h2, h3, zero_mul, hMcb, add_zero] at h
      have hne_cb : (lam c - lam b) / 2 ≠ 0 := by
        have : lam c ≠ lam b := by rwa [← hne]
        exact div_ne_zero (sub_ne_zero.mpr this) (by norm_num)
      have hM0 : 2 * M a b / s2 = 0 := (mul_eq_zero.mp h).resolve_left hne_cb
      have : 2 * M a b = 0 := (div_eq_zero_iff.mp hM0).resolve_right hs2_ne
      linarith
  -- Step 4: For all a, b, c : Fin d, (lam a - lam c) * (M b b - M c c) = (M a a - M c c) * (lam b - lam c)
  have hprop : ∀ a b c : Fin d,
      (lam a - lam c) * (M b b - M c c) = (M a a - M c c) * (lam b - lam c) := by
    intro a b c
    by_cases hab : a = b
    · subst hab; ring
    by_cases hac : a = c
    · subst hac; ring
    by_cases hbc : b = c
    · subst hbc; ring
    let s2 := Real.sqrt 2
    have hs2_ne : s2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hs2_sq : s2 * s2 = 2 := Real.mul_self_sqrt (by norm_num)
    let u : Fin d → ℝ := fun i => (if i = a then 1 else 0) / s2 + (if i = b then 1 else 0) / s2
    let v : Fin d → ℝ := fun i => (if i = a then 1 else 0) / 2 - (if i = b then 1 else 0) / 2 +
      (if i = c then 1 else 0) / s2
    have hu : ∑ i, u i * u i = 1 := by
      have hterm : ∀ i, u i * u i = (if i = a then 1 / 2 else 0) + (if i = b then 1 / 2 else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [u, hab]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
        · by_cases hib : i = b
          · subst hib; simp [u, hia]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
          · simp [u, hia, hib]
      simp_rw [hterm, Finset.sum_add_distrib]; simp; norm_num
    have hv : ∑ i, v i * v i = 1 := by
      have hterm : ∀ i, v i * v i = (if i = a then 1 / 4 else 0) + (if i = b then 1 / 4 else 0) +
          (if i = c then 1 / 2 else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [v, hab, hac]; norm_num
        · by_cases hib : i = b
          · subst hib; simp [v, hia, hbc]; norm_num
          · by_cases hic : i = c
            · subst hic; simp [v, hia, hib]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
            · simp [v, hia, hib, hic]
      simp_rw [hterm, Finset.sum_add_distrib]; simp; norm_num
    have huv : ∑ i, u i * v i = 0 := by
      have hterm : ∀ i, u i * v i = (if i = a then 1 / (2 * s2) else 0) - (if i = b then 1 / (2 * s2) else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [u, v, hab, hac]
        · by_cases hib : i = b
          · subst hib; simp [u, v, hia, hbc]
          · simp [u, v, hia, hib]
      simp_rw [hterm, Finset.sum_sub_distrib]; simp
    have h := hdet0 u v hu hv huv
    have hM_diag : ∀ f : Fin d → Fin d → ℝ,
        (∑ i : Fin d, ∑ j : Fin d, M i j * f i j) = ∑ i : Fin d, M i i * f i i := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro j _ hj; rw [hM_off i j (Ne.symm hj), zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hM_diag, hM_diag] at h
    have hevalR : ∀ g : Fin d → ℝ,
        (∑ i : Fin d, g i * (u i * u i - v i * v i)) = (g a + g b - 2 * g c) / 4 := by
      intro g
      have hterm : ∀ i, g i * (u i * u i - v i * v i) =
          (if i = a then g a / 4 else 0) + (if i = b then g b / 4 else 0) -
          (if i = c then g c / 2 else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [u, v, hab, hac]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]; ring
        · by_cases hib : i = b
          · subst hib; simp [u, v, hia, hbc]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]; ring
          · by_cases hic : i = c
            · subst hic; simp [u, v, hia, hib]; field_simp [hs2_ne]; rw [show s2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
            · simp [u, v, hia, hib, hic]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]; simp; ring
    have hevalI : ∀ g : Fin d → ℝ,
        (∑ i : Fin d, g i * (u i * v i + v i * u i)) = (g a - g b) / s2 := by
      intro g
      have hterm : ∀ i, g i * (u i * v i + v i * u i) =
          (if i = a then g a / s2 else 0) - (if i = b then g b / s2 else 0) := by
        intro i
        by_cases hia : i = a
        · subst hia; simp [u, v, hab, hac]; ring
        · by_cases hib : i = b
          · subst hib; simp [u, v, hia, hbc]; ring
          · simp [u, v, hia, hib]
      simp_rw [hterm, Finset.sum_sub_distrib]; simp; ring
    rw [hevalR lam, hevalI (fun i => M i i), hevalI lam, hevalR (fun i => M i i)] at h
    have hmul : ((lam a + lam b - 2 * lam c) / 4 * ((M a a - M b b) / s2)) * (4 * s2) =
        ((lam a - lam b) / s2 * ((M a a + M b b - 2 * M c c) / 4)) * (4 * s2) :=
      congrArg (· * (4 * s2)) h
    have h4s2 : 4 * s2 ≠ 0 := mul_ne_zero (by norm_num) hs2_ne
    have hsimp : (lam a + lam b - 2 * lam c) * (M a a - M b b) =
        (lam a - lam b) * (M a a + M b b - 2 * M c c) := by
      field_simp [hs2_ne] at hmul
      linarith
    linarith
  -- Step 5: Conclude H2 = α • H1
  obtain ⟨a0, c0, hne0⟩ := hex_ne
  let α : ℝ := (M a0 a0 - M c0 c0) / (lam a0 - lam c0)
  have hdiff : ∀ b : Fin d, M b b - M c0 c0 = α * (lam b - lam c0) := by
    intro b
    have h := hprop a0 b c0
    dsimp only [α]
    field_simp [sub_ne_zero.mpr hne0]
    linarith
  have hsum_diff : (∑ b : Fin d, (M b b - M c0 c0)) = ∑ b : Fin d, α * (lam b - lam c0) :=
    Finset.sum_congr rfl fun b _ => hdiff b
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_diff
  have hMsum : (∑ b : Fin d, M b b) = 0 := hMtr
  rw [hMsum, htr1] at hsum_diff
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0_eq : M c0 c0 = α * lam c0 := by
    have : (d : ℝ) * (M c0 c0 - α * lam c0) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hd0
    linarith
  have hM_eq : M = α • Matrix.diagonal lam := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      linarith [hdiff i, hc0_eq]
    · simp [hM_off i j hij, Matrix.diagonal, hij]
  have hH2_eq : H2 = α • H1 := by
    apply Subtype.ext
    change H2.val = α • H1.val
    calc H2.val = (U * U.transpose) * H2.val * (U * U.transpose) := by
            rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = U * M * U.transpose := by
            dsimp only [M]; simp only [Matrix.mul_assoc]
      _ = U * (α • Matrix.diagonal lam) * U.transpose := by rw [hM_eq]
      _ = α • (U * Matrix.diagonal lam * U.transpose) := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
      _ = α • H1.val := by rw [← hH1spec]
  exact hnot α hH2_eq

-- Helper: single-step nonzero probe for any nonzero H ∈ Sym0 d
private lemma A16D.exists_nonzero_probe {d : ℕ} (hd : 2 ≤ d) (H : A16D.Sym0 d) (hH : H ≠ 0) :
    ∃ ψ : RealChannelCalibration.PureMaximizer d, A16D.frob H.val (A16D.probeR ψ).val ≠ 0 := by
  obtain ⟨U, lam, hUtU, _, hHspec, htr⟩ := A16D.spectral_decomp H.prop.1
  rw [H.prop.2] at htr
  have hex_ne : ∃ a b : Fin d, lam a ≠ lam b := by
    by_contra hall
    push_neg at hall
    have h0 : Fin d := ⟨0, by omega⟩
    have hsum : (∑ k : Fin d, lam k) = (d : ℝ) * lam h0 := by
      calc (∑ k : Fin d, lam k) = ∑ _k : Fin d, lam h0 := Finset.sum_congr rfl fun k _ => hall k h0
        _ = (d : ℝ) * lam h0 := by simp
    rw [htr] at hsum
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlam0 : lam h0 = 0 := (mul_eq_zero.mp hsum.symm).resolve_left hd0
    apply hH; apply Subtype.ext; rw [hHspec]
    have hdiag : Matrix.diagonal lam = 0 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, fun k => (hall k h0).trans hlam0]
    simp [hdiag]
  obtain ⟨a, b, hne⟩ := hex_ne
  have hab : a ≠ b := fun h => hne (congrArg lam h)
  have hcol : ∀ k l : Fin d, (∑ x : Fin d, U x k * U x l) = if k = l then 1 else 0 := by
    intro k l
    have hkl := congrFun (congrFun hUtU k) l
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hkl
  let ψ := A16D.mkPure (fun x => U x a) (fun x => U x b)
    (by simpa using hcol a a) (by simpa using hcol b b) (by simpa [hab] using hcol a b)
  refine ⟨ψ, ?_⟩
  rw [(A16D.frob_mkPure H.val (fun x => U x a) (fun x => U x b)
    (by simpa using hcol a a) (by simpa using hcol b b) (by simpa [hab] using hcol a b)).1]
  have heval : ∀ r : Fin d, (∑ x : Fin d, ∑ y : Fin d, H.val x y * (U x r * U y r)) = lam r := by
    intro r
    have hH_entry : ∀ x y : Fin d, H.val x y = ∑ k : Fin d, lam k * U x k * U y k := by
      intro x y
      have hxy := congrFun (congrFun hHspec x) y
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply] at hxy
      rw [hxy]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (∑ j : Fin d, U x j * (if j = k then lam j else 0)) = U x k * lam k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hk]; ring
    simp_rw [hH_entry, Finset.sum_mul]
    have h0 : (∑ x : Fin d, ∑ y : Fin d, ∑ k : Fin d, lam k * U x k * U y k * (U x r * U y r)) =
        ∑ k : Fin d, lam k * ((∑ x : Fin d, U x k * U x r) * (∑ y : Fin d, U y k * U y r)) := by
      have h1 : ∀ x : Fin d, (∑ y : Fin d, ∑ k : Fin d, lam k * U x k * U y k * (U x r * U y r)) =
          ∑ k : Fin d, ∑ y : Fin d, lam k * U x k * U y k * (U x r * U y r) := fun _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_; ring
    rw [h0]
    rw [Finset.sum_eq_single r]
    · simp [hcol r r]
    · intro k _ hk; simp [hcol k r, hk]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hsub : (∑ x : Fin d, ∑ y : Fin d, H.val x y * (U x a * U y a - U x b * U y b)) = lam a - lam b := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, heval]
  rw [hsub]
  exact div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)

-- Greedy spanning construction: k probes span dimension >= min (2 * k) D
private lemma A16D.exists_probes_dim {d : ℕ} (hd : 2 ≤ d) :
    ∀ k : ℕ, ∃ probes : Fin k → RealChannelCalibration.PureMaximizer d,
      min (2 * k) (Module.finrank ℝ (A16D.Sym0 d)) ≤
        Module.finrank ℝ (Submodule.span ℝ
          (Set.range (fun p : Fin k => A16D.probeR (probes p)) ∪
           Set.range (fun p : Fin k => A16D.probeI (probes p)))) := by
  intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp
  | succ k ih =>
    obtain ⟨probes, hdim⟩ := ih
    let W : Submodule ℝ (A16D.Sym0 d) := Submodule.span ℝ
      (Set.range (fun p : Fin k => A16D.probeR (probes p)) ∪
       Set.range (fun p : Fin k => A16D.probeI (probes p)))
    let D := Module.finrank ℝ (A16D.Sym0 d)
    -- Orthogonal complement of W under frob
    let perpMap : A16D.Sym0 d →ₗ[ℝ] (W →ₗ[ℝ] ℝ) :=
      { toFun := fun H =>
          { toFun := fun X => A16D.frob H.val X.val.val
            map_add' := fun X Y => by simp [A16D.frob, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c X => by simp [A16D.frob, Finset.mul_sum, mul_left_comm c] }
        map_add' := fun A B => by ext X; simp [A16D.frob, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c A => by ext X; simp [A16D.frob, Finset.mul_sum, mul_assoc] }
    let perpW : Submodule ℝ (A16D.Sym0 d) := LinearMap.ker perpMap
    have hperp_dim : D - Module.finrank ℝ W ≤ Module.finrank ℝ perpW := by
      have hrn := LinearMap.finrank_range_add_finrank_ker perpMap
      have hrg : Module.finrank ℝ (LinearMap.range perpMap) ≤ Module.finrank ℝ W := by
        calc _ ≤ Module.finrank ℝ (W →ₗ[ℝ] ℝ) := Submodule.finrank_le _
          _ = Module.finrank ℝ W := by
            change Module.finrank ℝ (Module.Dual ℝ ↥W) = Module.finrank ℝ ↥W
            exact Subspace.dual_finrank_eq (K := ℝ) (V := ↥W)
      change _ + Module.finrank ℝ perpW = D at hrn
      omega
    have hW_le_D : Module.finrank ℝ W ≤ D := Submodule.finrank_le W
    -- Helper to extend probes by one ψ
    have hext_span : ∀ ψ : RealChannelCalibration.PureMaximizer d,
        Submodule.span ℝ
          (Set.range (fun p : Fin (k + 1) => A16D.probeR (Fin.snoc (α := fun _ => RealChannelCalibration.PureMaximizer d) probes ψ p)) ∪
           Set.range (fun p : Fin (k + 1) => A16D.probeI (Fin.snoc (α := fun _ => RealChannelCalibration.PureMaximizer d) probes ψ p))) =
        W ⊔ Submodule.span ℝ {A16D.probeR ψ, A16D.probeI ψ} := by
      intro ψ
      rw [← Submodule.span_union]
      congr 1
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · refine Fin.lastCases ?_ ?_ p
          · right; left; simp
          · intro j; left; left; exact ⟨j, by simp⟩
        · refine Fin.lastCases ?_ ?_ p
          · right; right; simp
          · intro j; left; right; exact ⟨j, by simp⟩
      · rintro ((⟨j, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl))
        · left; exact ⟨j.castSucc, by simp⟩
        · right; exact ⟨j.castSucc, by simp⟩
        · left; exact ⟨Fin.last k, by simp⟩
        · right; exact ⟨Fin.last k, by simp⟩
    by_cases hfull : Module.finrank ℝ W = D
    · -- Already full; pick any probe
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      have he01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      let ψ0 := A16D.mkPure (fun i => if i = i0 then 1 else 0) (fun i => if i = i1 then 1 else 0)
        (by simp) (by simp)
        (by apply Finset.sum_eq_zero; intro i _; by_cases hi : i = i0 <;> simp [hi, he01])
      refine ⟨Fin.snoc (α := fun _ => RealChannelCalibration.PureMaximizer d) probes ψ0, ?_⟩
      rw [hext_span ψ0]
      have hge : Module.finrank ℝ W ≤ Module.finrank ℝ ((W ⊔ Submodule.span ℝ {A16D.probeR ψ0, A16D.probeI ψ0} : Submodule ℝ (A16D.Sym0 d))) :=
        Submodule.finrank_mono le_sup_left
      omega
    · by_cases hcodim1 : Module.finrank ℝ W + 1 = D
      · -- Codim 1: step by 1
        have hperp_pos : 0 < Module.finrank ℝ perpW := by omega
        have hne_bot : perpW ≠ ⊥ := fun h => by rw [h, finrank_bot] at hperp_pos; omega
        obtain ⟨H, hHmem, hHne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        obtain ⟨ψ, hψ⟩ := A16D.exists_nonzero_probe hd H hHne
        refine ⟨Fin.snoc (α := fun _ => RealChannelCalibration.PureMaximizer d) probes ψ, ?_⟩
        rw [hext_span ψ]
        have hnotW : A16D.probeR ψ ∉ W := by
          intro hmem
          have h0 : A16D.frob H.val (A16D.probeR ψ).val = 0 := by
            change perpMap H = 0 at hHmem
            exact LinearMap.congr_fun hHmem ⟨A16D.probeR ψ, hmem⟩
          exact hψ h0
        have hlt : W < W ⊔ Submodule.span ℝ {A16D.probeR ψ, A16D.probeI ψ} := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          have hmem : A16D.probeR ψ ∈ W ⊔ Submodule.span ℝ {A16D.probeR ψ, A16D.probeI ψ} :=
            Submodule.mem_sup_right (Submodule.subset_span (by simp))
          rw [← heq] at hmem
          exact hnotW hmem
        have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · -- Codim >= 2: step by 2!
        have hperp_ge2 : 2 ≤ Module.finrank ℝ perpW := by omega
        have hne_bot : perpW ≠ ⊥ := fun h => by rw [h, finrank_bot] at hperp_ge2; omega
        obtain ⟨H1, hH1mem, hH1ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
        have hexH2 : ∃ H2 ∈ perpW, ∀ α : ℝ, H2 ≠ α • H1 := by
          by_contra hall
          push_neg at hall
          have hle : perpW ≤ Submodule.span ℝ {H1} := by
            intro X hX
            obtain ⟨α, hα⟩ := hall X hX
            rw [hα]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton H1))
          have h1 : Module.finrank ℝ (Submodule.span ℝ {H1}) ≤ 1 := by
            simpa using finrank_span_le_card ({H1} : Set (A16D.Sym0 d))
          have h2 := Submodule.finrank_mono hle
          omega
        obtain ⟨H2, hH2mem, hH2not⟩ := hexH2
        obtain ⟨ψ, hdet⟩ := A16D.exists_indep_probe hd H1 H2 hH1ne hH2not
        refine ⟨Fin.snoc (α := fun _ => RealChannelCalibration.PureMaximizer d) probes ψ, ?_⟩
        rw [hext_span ψ]
        let S := Submodule.span ℝ {A16D.probeR ψ, A16D.probeI ψ}
        have hdisj : W ⊓ S = ⊥ := by
          rw [eq_bot_iff]
          intro X ⟨hXW, hXS⟩
          change X ∈ Submodule.span ℝ {A16D.probeR ψ, A16D.probeI ψ} at hXS
          rw [Submodule.mem_span_pair] at hXS
          obtain ⟨c1, c2, hXeq⟩ := hXS
          have h1 : A16D.frob H1.val X.val = 0 := by
            change perpMap H1 = 0 at hH1mem
            exact LinearMap.congr_fun hH1mem ⟨X, hXW⟩
          have h2 : A16D.frob H2.val X.val = 0 := by
            change perpMap H2 = 0 at hH2mem
            exact LinearMap.congr_fun hH2mem ⟨X, hXW⟩
          have hf_lin : ∀ H : A16D.Sym0 d,
              A16D.frob H.val X.val = c1 * A16D.frob H.val (A16D.probeR ψ).val +
                c2 * A16D.frob H.val (A16D.probeI ψ).val := by
            intro H
            rw [← hXeq]
            simp [A16D.frob, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
          rw [hf_lin H1] at h1
          rw [hf_lin H2] at h2
          have hc1 : c1 * (A16D.frob H1.val (A16D.probeR ψ).val * A16D.frob H2.val (A16D.probeI ψ).val -
              A16D.frob H1.val (A16D.probeI ψ).val * A16D.frob H2.val (A16D.probeR ψ).val) = 0 := by
            linear_combination A16D.frob H2.val (A16D.probeI ψ).val * h1 -
              A16D.frob H1.val (A16D.probeI ψ).val * h2
          have hc2 : c2 * (A16D.frob H1.val (A16D.probeR ψ).val * A16D.frob H2.val (A16D.probeI ψ).val -
              A16D.frob H1.val (A16D.probeI ψ).val * A16D.frob H2.val (A16D.probeR ψ).val) = 0 := by
            linear_combination A16D.frob H1.val (A16D.probeR ψ).val * h2 -
              A16D.frob H2.val (A16D.probeR ψ).val * h1
          have hdet_ne : A16D.frob H1.val (A16D.probeR ψ).val * A16D.frob H2.val (A16D.probeI ψ).val -
              A16D.frob H1.val (A16D.probeI ψ).val * A16D.frob H2.val (A16D.probeR ψ).val ≠ 0 :=
            sub_ne_zero.mpr hdet
          have hc10 : c1 = 0 := (mul_eq_zero.mp hc1).resolve_right hdet_ne
          have hc20 : c2 = 0 := (mul_eq_zero.mp hc2).resolve_right hdet_ne
          rw [← hXeq, hc10, hc20]; simp
        have hSdim : Module.finrank ℝ S = 2 := by
          have hli : LinearIndependent ℝ ![A16D.probeR ψ, A16D.probeI ψ] := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            have h1 : g 0 * A16D.frob H1.val (A16D.probeR ψ).val +
                g 1 * A16D.frob H1.val (A16D.probeI ψ).val = 0 := by
              have h0 : A16D.frob H1.val (∑ i : Fin 2, g i • ![A16D.probeR ψ, A16D.probeI ψ] i).val = 0 := by
                rw [hg]; simp [A16D.frob]
              rw [Fin.sum_univ_two] at h0
              simpa [A16D.frob, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm] using h0
            have h2 : g 0 * A16D.frob H2.val (A16D.probeR ψ).val +
                g 1 * A16D.frob H2.val (A16D.probeI ψ).val = 0 := by
              have h0 : A16D.frob H2.val (∑ i : Fin 2, g i • ![A16D.probeR ψ, A16D.probeI ψ] i).val = 0 := by
                rw [hg]; simp [A16D.frob]
              rw [Fin.sum_univ_two] at h0
              simpa [A16D.frob, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm] using h0
            have hdet_ne : A16D.frob H1.val (A16D.probeR ψ).val * A16D.frob H2.val (A16D.probeI ψ).val -
                A16D.frob H1.val (A16D.probeI ψ).val * A16D.frob H2.val (A16D.probeR ψ).val ≠ 0 :=
              sub_ne_zero.mpr hdet
            have hg0 : g 0 = 0 := (mul_eq_zero.mp (by
              linear_combination A16D.frob H2.val (A16D.probeI ψ).val * h1 -
                A16D.frob H1.val (A16D.probeI ψ).val * h2)).resolve_right hdet_ne
            have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
              linear_combination A16D.frob H1.val (A16D.probeR ψ).val * h2 -
                A16D.frob H2.val (A16D.probeR ψ).val * h1)).resolve_right hdet_ne
            intro i; fin_cases i <;> assumption
          have hrange : Set.range ![A16D.probeR ψ, A16D.probeI ψ] = {A16D.probeR ψ, A16D.probeI ψ} := by
            ext x; simp [Fin.exists_fin_two]; tauto
          rw [show S = Submodule.span ℝ (Set.range ![A16D.probeR ψ, A16D.probeI ψ]) by rw [hrange]]
          rw [finrank_span_eq_card hli]; simp
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq W S
        rw [hdisj, finrank_bot, add_zero, hSdim] at hadd
        dsimp only [S] at hadd
        change min (2 * k) D ≤ Module.finrank ℝ W at hdim
        omega

theorem wishpool_solution : wishpool_target_prop := by
  intro d e hd he
  dsimp only
  let D := d * (d + 1) / 2 - 1
  refine ⟨?_, ?_⟩
  · -- Upper bound: (D + 1) / 2 probes suffice
    obtain ⟨probes, hdim⟩ := A16D.exists_probes_dim hd ((D + 1) / 2)
    have hD_eq : Module.finrank ℝ (A16D.Sym0 d) = D := A16D.finrank_sym0 d hd
    rw [hD_eq] at hdim
    have hmin : min (2 * ((D + 1) / 2)) D = D := min_eq_right (by omega)
    rw [hmin] at hdim
    let W := Submodule.span ℝ
      (Set.range (fun p : Fin ((D + 1) / 2) => A16D.probeR (probes p)) ∪
       Set.range (fun p : Fin ((D + 1) / 2) => A16D.probeI (probes p)))
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le W) (by rw [hD_eq]; exact hdim))
    refine ⟨probes, fun r K _hTP hfreeze ψ i j => ?_⟩
    -- Let M = symPart ((K i)^T * K j) and M0 = tracelessPart M ∈ Sym0 d
    let M : Matrix (Fin d) (Fin d) ℝ := (2 : ℝ)⁻¹ • ((K i).transpose * K j + (K j).transpose * K i)
    have hMsym : M.transpose = M := by
      dsimp only [M]
      rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]
    let c : ℝ := Matrix.trace M / (d : ℝ)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let M0 : A16D.Sym0 d := ⟨M - c • (1 : Matrix (Fin d) (Fin d) ℝ),
      ⟨by show (M - c • (1 : Matrix (Fin d) (Fin d) ℝ)).transpose = M - c • 1
          rw [Matrix.transpose_sub, hMsym, Matrix.transpose_smul, Matrix.transpose_one],
       by show Matrix.trace (M - c • (1 : Matrix (Fin d) (Fin d) ℝ)) = 0
          have h1 : Matrix.trace (c • (1 : Matrix (Fin d) (Fin d) ℝ)) = c * (d : ℝ) := by
            rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
          rw [Matrix.trace_sub, h1]
          dsimp only [c]; field_simp [hd0]; ring⟩⟩
    have hM0_orth : ∀ X ∈ W, A16D.frob M0.val X.val = 0 := by
      intro X hX
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
      · rintro Y (⟨p, rfl⟩ | ⟨p, rfl⟩)
        · have hfp := hfreeze p i j
          rw [A16D.kraus_quad] at hfp
          have hM_eq : ∀ a b : Fin d,
              ((((K i).transpose * K j + (K j).transpose * K i) a b / 2 : ℝ) : ℂ) =
              ((M0.val a b : ℝ) : ℂ) + (c : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) := by
            intro a b
            dsimp only [M0, M]
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
          have hquadM0 : (∑ a : Fin d, ∑ b : Fin d, (M0.val a b : ℂ) * (probes p).val a * (probes p).val b) = 0 := by
            have h1 := A16D.quad_id (probes p)
            have h2 : (∑ a : Fin d, ∑ b : Fin d,
                ((((K i).transpose * K j + (K j).transpose * K i) a b / 2 : ℝ) : ℂ) *
                  (probes p).val a * (probes p).val b) =
                (∑ a : Fin d, ∑ b : Fin d, (M0.val a b : ℂ) * (probes p).val a * (probes p).val b) +
                (c : ℂ) * (∑ a : Fin d, ∑ b : Fin d,
                  (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) * (probes p).val a * (probes p).val b) := by
              simp_rw [hM_eq, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            rw [h2, h1, mul_zero, add_zero] at hfp
            exact hfp
          rw [A16D.quad_eq_frob] at hquadM0
          have hre := congrArg Complex.re hquadM0
          simpa using hre
        · have hfp := hfreeze p i j
          rw [A16D.kraus_quad] at hfp
          have hM_eq : ∀ a b : Fin d,
              ((((K i).transpose * K j + (K j).transpose * K i) a b / 2 : ℝ) : ℂ) =
              ((M0.val a b : ℝ) : ℂ) + (c : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) := by
            intro a b
            dsimp only [M0, M]
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
          have hquadM0 : (∑ a : Fin d, ∑ b : Fin d, (M0.val a b : ℂ) * (probes p).val a * (probes p).val b) = 0 := by
            have h1 := A16D.quad_id (probes p)
            have h2 : (∑ a : Fin d, ∑ b : Fin d,
                ((((K i).transpose * K j + (K j).transpose * K i) a b / 2 : ℝ) : ℂ) *
                  (probes p).val a * (probes p).val b) =
                (∑ a : Fin d, ∑ b : Fin d, (M0.val a b : ℂ) * (probes p).val a * (probes p).val b) +
                (c : ℂ) * (∑ a : Fin d, ∑ b : Fin d,
                  (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) * (probes p).val a * (probes p).val b) := by
              simp_rw [hM_eq, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
            rw [h2, h1, mul_zero, add_zero] at hfp
            exact hfp
          rw [A16D.quad_eq_frob] at hquadM0
          have him := congrArg Complex.im hquadM0
          simpa using him
      · simp [A16D.frob]
      · intro X Y _ _ hX hY
        unfold A16D.frob at hX hY ⊢
        simp only [Submodule.coe_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        linarith
      · intro r X _ hX
        simp only [Submodule.coe_smul, A16D.frob, Matrix.smul_apply, smul_eq_mul]
        have : (∑ a : Fin d, ∑ b : Fin d, M0.val a b * (r * X.val a b)) =
            r * (∑ a : Fin d, ∑ b : Fin d, M0.val a b * X.val a b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [this]; change r * A16D.frob M0.val X.val = 0; rw [hX, mul_zero]
    have hM0_zero : M0.val = 0 := A16D.frob_self_eq_zero (hM0_orth M0 (by rw [htop]; trivial))
    rw [A16D.kraus_quad]
    have hM_eq : ∀ a b : Fin d,
        ((((K i).transpose * K j + (K j).transpose * K i) a b / 2 : ℝ) : ℂ) =
        (c : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) := by
      intro a b
      have h0 : M a b - c * (1 : Matrix (Fin d) (Fin d) ℝ) a b = 0 := congrFun (congrFun hM0_zero a) b
      have h1 : M a b = c * (1 : Matrix (Fin d) (Fin d) ℝ) a b := sub_eq_zero.mp h0
      have h2 : ((K i).transpose * K j + (K j).transpose * K i) a b / 2 = M a b := by
        dsimp only [M]; simp [div_eq_inv_mul]
      rw [h2, h1]; push_cast; rfl
    simp_rw [hM_eq]
    have hpull : (∑ a : Fin d, ∑ b : Fin d,
        (c : ℂ) * (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) =
        (c : ℂ) * (∑ a : Fin d, ∑ b : Fin d,
          (((1 : Matrix (Fin d) (Fin d) ℝ) a b : ℝ) : ℂ) * ψ.val a * ψ.val b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hpull, A16D.quad_id, mul_zero]
  · -- Lower bound
    rintro n ⟨probes, hcert⟩
    exact A16D.lower_bound hd he probes hcert
