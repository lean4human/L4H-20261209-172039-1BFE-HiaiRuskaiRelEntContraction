import Target

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RelativeContraction

variable {d e : ℕ}

abbrev Mat (d : ℕ) := HiaiRuskaiMatrix d
abbrev Uni (d : ℕ) := unitary (Mat d)

def cross (u v : Uni d) (X : Mat d) := (u.val)ᴴ * X * v.val
def overlap (u v : Uni d) := (u.val)ᴴ * v.val
def diagonalR (x : Fin d → ℝ) : Mat d := diagonal fun i => (x i : ℂ)

structure Frame (X : Mat d) where
  u : Uni d
  a : Fin d → ℝ
  nn : ∀ i, 0 ≤ a i
  repr : X = u.val * diagonalR a * u.valᴴ
  logs : cfc Real.log X = u.val * diagonalR (Real.log ∘ a) * u.valᴴ

variable {X Y : Mat d}

def frame (h : X.PosSemidef) : Frame X where
  u := h.isHermitian.eigenvectorUnitary
  a := h.isHermitian.eigenvalues
  nn := h.eigenvalues_nonneg
  repr := h.isHermitian.spectral_theorem
  logs := h.isHermitian.cfc_eq _

lemma un (u : Uni d) : u.valᴴ * u.val = 1 := u.property.1
lemma un' (u : Uni d) : u.val * u.valᴴ = 1 := u.property.2

lemma recover (u v : Uni d) (X : Mat d) : u.val * cross u v X * v.valᴴ = X := by
  rw [cross,← Matrix.mul_assoc,← Matrix.mul_assoc,un',one_mul,Matrix.mul_assoc,un',mul_one]

lemma left_entry (f : Frame X) (v : Uni d) (i j : Fin d) :
    cross f.u v X i j = f.a i * overlap f.u v i j := by
  have h : f.u.valᴴ * X = diagonalR f.a * f.u.valᴴ := by
    calc
      _ = f.u.valᴴ * (f.u.val * diagonalR f.a * f.u.valᴴ) := congrArg (f.u.valᴴ * ·) f.repr
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,un,one_mul]
  rw [cross,h,Matrix.mul_assoc,diagonalR,diagonal_mul,overlap]

lemma right_entry (u : Uni d) (g : Frame Y) (i j : Fin d) :
    cross u g.u Y i j = overlap u g.u i j * g.a j := by
  have h : Y * g.u.val = g.u.val * diagonalR g.a := by
    calc
      _ = (g.u.val * diagonalR g.a * g.u.valᴴ) * g.u.val := congrArg (· * g.u.val) g.repr
      _ = _ := by rw [Matrix.mul_assoc _ _ g.u.val,un,mul_one]
  rw [cross,Matrix.mul_assoc,h,← Matrix.mul_assoc,diagonalR,mul_diagonal,overlap]

lemma log_entry (f : Frame X) (g : Frame Y) (i j : Fin d) :
    cross f.u g.u (X * (cfc Real.log X - cfc Real.log Y)) i j =
    (f.a i : ℂ) * (Real.log (f.a i) - (Real.log (g.a j) : ℂ)) * overlap f.u g.u i j := by
  have h : f.u.valᴴ * X = diagonalR f.a * f.u.valᴴ := by
    calc
      _ = f.u.valᴴ * (f.u.val * diagonalR f.a * f.u.valᴴ) := congrArg (f.u.valᴴ * ·) f.repr
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,un,one_mul]
  have l : f.u.valᴴ * cfc Real.log X = diagonalR (Real.log ∘ f.a) * f.u.valᴴ := by
    rw [f.logs,← Matrix.mul_assoc,← Matrix.mul_assoc,un,one_mul]
  have r : cfc Real.log Y * g.u.val = g.u.val * diagonalR (Real.log ∘ g.a) := by
    rw [g.logs,Matrix.mul_assoc _ _ g.u.val,un,mul_one]
  rw [cross,← Matrix.mul_assoc _ X,h,Matrix.mul_assoc (diagonalR _),
    Matrix.mul_sub,l,Matrix.mul_assoc (diagonalR f.a),Matrix.sub_mul,Matrix.mul_assoc _ (cfc Real.log Y),r,
    ← Matrix.mul_assoc _ g.u.val,Matrix.mul_assoc (diagonalR (Real.log ∘ f.a))]
  simp only [diagonalR,diagonal_mul,Matrix.sub_apply,mul_diagonal,Function.comp_apply,overlap]
  ring

lemma column (u v : Uni d) (Z : Mat d) (j : Fin d) :
    (v.valᴴ * Z * v.val) j j =
    ∑ i, star (overlap u v i j) * cross u v Z i j := by
  change _ = ((overlap u v)ᴴ * cross u v Z) j j
  rw [overlap,cross,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc _ u.val,← Matrix.mul_assoc u.val,← Matrix.mul_assoc u.val,un',one_mul,
    Matrix.mul_assoc]

lemma trace_cross (u v : Uni d) (Z : Mat d) :
    Z.trace.re = ∑ j, ∑ i, (star (overlap u v i j) * cross u v Z i j).re := by
  have h : Z.trace = (v.valᴴ * Z * v.val).trace := by
    rw [trace_mul_cycle,un',one_mul]
  rw [h,Matrix.trace]
  simp only [Matrix.diag_apply,column u,Complex.re_sum]

lemma weight_eq (x : ℝ) (z : ℂ) : (star z * (x * z)).re = x * Complex.normSq z := by
  rw [show star z * (x * z) = (x:ℂ) * (z * star z) by ring]
  change ((x:ℂ) * (z * (starRingEnd ℂ) z)).re = _
  rw [Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

def defect (a b : ℝ) := a * (Real.log a - Real.log b) - a + b

lemma entropy_sum (f : Frame X) (g : Frame Y) (ht : X.trace = Y.trace) :
    hiaiRuskaiEntropy d X Y =
      ∑ j, ∑ i, defect (f.a i) (g.a j) * Complex.normSq (overlap f.u g.u i j) := by
  let Z := X * (cfc Real.log X - cfc Real.log Y)
  have h : hiaiRuskaiEntropy d X Y = Z.trace.re - X.trace.re + Y.trace.re := by
    rw [ht,sub_add_cancel]
    rfl
  rw [h,trace_cross f.u g.u Z,trace_cross f.u g.u X,trace_cross f.u g.u Y,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold Z
  rw [log_entry f g,left_entry f,right_entry _ g,mul_comm (overlap _ _ _ _) (g.a j : ℂ),
    ← Complex.ofReal_sub,← Complex.ofReal_mul,weight_eq,weight_eq,weight_eq,defect]
  ring

section
variable {X Y : Mat d}

lemma defect_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    0 < defect a b := by
  rcases ha.eq_or_lt with h|h
  · simpa [defect,← h] using hb
  have hs := Real.log_lt_sub_one_of_pos (div_pos hb h)
    (fun e => hne ((div_eq_one_iff_eq h.ne').mp e).symm)
  rw [Real.log_div hb.ne' h.ne'] at hs
  have hl := mul_lt_mul_of_pos_left hs h
  rw [mul_sub a (b/a),mul_div_cancel₀ _ h.ne'] at hl
  unfold defect
  linarith

lemma defect_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ defect a b := by
  by_cases h : a = b
  · simp [defect,h]
  exact (defect_pos ha hb h).le

lemma entropy_pos (hx : X.PosDef) (hy : Y.PosDef) (ht : X.trace = Y.trace)
    (hne : X ≠ Y) : 0 < hiaiRuskaiEntropy d X Y := by
  let f := frame hx.posSemidef
  let g := frame hy.posSemidef
  have hg (j) : 0 < g.a j := hy.eigenvalues_pos j
  let t (j i) := defect (f.a i) (g.a j) * Complex.normSq (overlap f.u g.u i j)
  have hn (j i) : 0 ≤ t j i :=
    mul_nonneg (defect_nn (f.nn i) (hg j)) (Complex.normSq_nonneg _)
  rw [entropy_sum f g ht]
  change 0 < ∑ j, ∑ i, t j i
  refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun i _ => hn j i) ?_
  intro h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg (s := Finset.univ) fun i _ => hn j i)).mp h.symm
  apply hne
  have eq : cross f.u g.u X = cross f.u g.u Y := by
    ext i j
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn j i)).mp
      (hz j (Finset.mem_univ _)) i (Finset.mem_univ _)
    rw [left_entry f,right_entry _ g]
    by_cases h : f.a i = g.a j
    · rw [h,mul_comm]
    have ho := Complex.normSq_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (defect_pos (f.nn i) (hg j) h).ne')
    rw [ho,mul_zero,zero_mul]
  exact (recover f.u g.u X).symm.trans
    ((congrArg (fun Z => f.u.val * Z * g.u.valᴴ) eq).trans (recover f.u g.u Y))

-- On a zero eigenvector of Y, the domination X ≤ cY forces the whole
-- corresponding column of weighted overlaps to vanish.
lemma zero_column (f : Frame X) (g : Frame Y) {c : ℂ}
    (hc : (c • Y - X).PosSemidef) (j : Fin d) (hj : g.a j = 0) (i : Fin d) :
    f.a i * Complex.normSq (overlap f.u g.u i j) = 0 := by
  have h := (Complex.nonneg_iff.mp
    (show 0 ≤ (g.u.valᴴ * (c • Y - X) * g.u.val) j j from
      (hc.conjTranspose_mul_mul_same g.u.val).diag_nonneg)).1
  rw [column f.u,Complex.re_sum] at h
  have he (k : Fin d) :
      (star (overlap f.u g.u k j) * cross f.u g.u (c • Y - X) k j).re =
      -(f.a k * Complex.normSq (overlap f.u g.u k j)) := by
    have hs : cross f.u g.u (c • Y - X) = c • cross f.u g.u Y - cross f.u g.u X := by
      simp only [cross,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    rw [hs,Matrix.sub_apply,Matrix.smul_apply,right_entry _ g,left_entry f,hj,
      Complex.ofReal_zero,mul_zero,smul_zero,zero_sub,mul_neg,Complex.neg_re,weight_eq]
  simp only [he,Finset.sum_neg_distrib,neg_nonneg] at h
  have nn (k : Fin d) (_ : k ∈ Finset.univ) :
      0 ≤ f.a k * Complex.normSq (overlap f.u g.u k j) :=
    mul_nonneg (f.nn k) (Complex.normSq_nonneg _)
  exact (Finset.sum_eq_zero_iff_of_nonneg nn).mp
    (le_antisymm h (Finset.sum_nonneg nn)) i (Finset.mem_univ _)

lemma entropy_nn (hx : X.PosSemidef) (hy : Y.PosSemidef) (ht : X.trace = Y.trace)
    {c : ℂ} (hc : (c • Y - X).PosSemidef) : 0 ≤ hiaiRuskaiEntropy d X Y := by
  let f := frame hx
  let g := frame hy
  rw [entropy_sum f g ht]
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro i _
  rcases (g.nn j).eq_or_lt with hj|hj
  · rcases mul_eq_zero.mp (zero_column f g hc j hj.symm i) with ha|ho
    · simp [defect,ha,← hj]
    · simp [ho]
  exact mul_nonneg (defect_nn (f.nn i) hj) (Complex.normSq_nonneg _)

end

section
variable {X Y : Mat d} {Φ : Mat d →ₗ[ℂ] Mat e}

def density (X : Mat d) := X.PosDef ∧ X.trace = 1

lemma channel_psd (hΦ : hiaiRuskaiIsChannel Φ) (hx : X.PosSemidef) :
    (Φ X).PosSemidef := by
  have h := hΦ.2 1 _ (hx.submatrix (fun i : Fin 1 × Fin d => i.2))
  exact h.submatrix (fun i : Fin e => ((0 : Fin 1), i))

lemma dominated [NeZero d] (hx : X.PosDef) (hy : Y.PosDef) :
    ∃ c : ℂ, (c • Y - X).PosSemidef := by
  have hs := hy.isStrictlyPositive
  obtain ⟨r,hr,hle⟩ := (CFC.exists_pos_algebraMap_le_iff Y
    (IsSelfAdjoint.of_nonneg hs.nonneg)).2 (fun _ h => hs.spectrum_pos h)
  have hu := IsSelfAdjoint.le_algebraMap_norm_self X
    (IsSelfAdjoint.of_nonneg hx.posSemidef.nonneg)
  rw [Algebra.algebraMap_eq_smul_one] at hle hu
  let c := ‖X‖ / r
  have h : X ≤ c • Y := by
    calc
      X ≤ ‖X‖ • (1 : Mat d) := hu
      _ = c • (r • (1 : Mat d)) := by rw [smul_smul,div_mul_cancel₀ _ hr.ne']
      _ ≤ _ := smul_le_smul_of_nonneg_left hle (div_nonneg (norm_nonneg _) hr.le)
  refine ⟨(c : ℂ),?_⟩
  have he : (c:ℂ) • Y = c • Y := by
    ext i j
    simp [Complex.real_smul]
  rw [he]
  exact (sub_nonneg.mpr h).posSemidef

lemma output_nn [NeZero d] (hΦ : hiaiRuskaiIsChannel Φ) (hx : density X) (hy : density Y) :
    0 ≤ hiaiRuskaiEntropy e (Φ X) (Φ Y) := by
  obtain ⟨c,hc⟩ := dominated hx.1 hy.1
  have hm := channel_psd hΦ hc
  rw [map_sub,map_smul] at hm
  exact entropy_nn (channel_psd hΦ hx.1.posSemidef) (channel_psd hΦ hy.1.posSemidef)
    (by rw [hΦ.1,hΦ.1,hx.2,hy.2]) hm

abbrev H := hiaiRuskaiEntropy
def S (d : ℕ) (X Y : Mat d) := H d X Y + H d Y X

lemma input_pos (hx : density X) (hy : density Y) (hne : X ≠ Y) : 0 < H d X Y :=
  entropy_pos hx.1 hy.1 (hx.2.trans hy.2.symm) hne

lemma input_nn (hx : density X) (hy : density Y) : 0 ≤ H d X Y := by
  by_cases h : X = Y
  · simp [h,H,hiaiRuskaiEntropy]
  exact (input_pos hx hy h).le

def mid (X Y : Mat d) := (1/2:ℂ) • (X+Y)

lemma mid_density (hx : density X) (hy : density Y) : density (mid X Y) := by
  refine ⟨(hx.1.add hy.1).smul (by norm_num [Complex.lt_def] : (0:ℂ) < 1/2),?_⟩
  simp only [mid,trace_smul,trace_add,hx.2,hy.2,smul_eq_mul]
  ring

lemma map_mid (Φ : Mat d →ₗ[ℂ] Mat e) (X Y : Mat d) :
    Φ (mid X Y) = mid (Φ X) (Φ Y) := by rw [mid,map_smul,map_add,mid]

end

section
variable {X Y : Mat d} {Φ : Mat d →ₗ[ℂ] Mat e} {c : ℝ}

lemma split_mid (X Y : Mat d) :
    H d X Y = H d X (mid X Y) + H d (mid X Y) Y + S d (mid X Y) Y := by
  simp only [S,H,hiaiRuskaiEntropy,mid,Matrix.smul_mul,Matrix.add_mul,Matrix.mul_sub,
    trace_smul,trace_add,trace_sub,smul_eq_mul,Complex.add_re,Complex.sub_re,
    Complex.mul_re,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.one_re,Complex.one_im]
  ring

lemma split_symm (X Y : Mat d) :
    S d X (mid X Y) + S d (mid X Y) Y = (1/2:ℝ) * S d X Y := by
  have h : mid Y X = mid X Y := by rw [mid,mid,add_comm]
  have h' := split_mid Y X
  rw [h] at h'
  have h'' := split_mid X Y
  unfold S at *
  linarith

def Bound (D : (n : ℕ) → Mat n → Mat n → ℝ) (Φ : Mat d →ₗ[ℂ] Mat e) (c : ℝ) :=
  ∀ X Y, density X → density Y → D e (Φ X) (Φ Y) ≤ c * D d X Y

-- On each subdivision the sum of the symmetric errors halves exactly.
lemma approximation [NeZero d] (hΦ : hiaiRuskaiIsChannel Φ)
    (hc : 0 ≤ c) (hs : Bound S Φ c) (n : ℕ) (hx : density X) (hy : density Y) :
    H e (Φ X) (Φ Y) ≤ c * H d X Y + (1/2:ℝ)^n * (c * S d X Y) := by
  induction n generalizing X Y with
  | zero =>
    rw [pow_zero,one_mul]
    have h := hs X Y hx hy
    unfold S at h ⊢
    have hn : 0 ≤ H e (Φ Y) (Φ X) := output_nn hΦ hy hx
    linarith [mul_nonneg hc (input_nn hx hy)]
  | succ n ih =>
    have hm := mid_density hx hy
    have l := ih hx hm
    have r := ih hm hy
    have q := hs _ _ hm hy
    have out := split_mid (Φ X) (Φ Y)
    rw [← map_mid] at out
    have err := congrArg (fun a => (1/2:ℝ)^n * (c * a)) (split_symm X Y)
    have base := congrArg (c * ·) (split_mid X Y)
    rw [pow_succ]
    linarith only [l,r,q,out,err,base]

theorem bound_equiv [NeZero d] (hΦ : hiaiRuskaiIsChannel Φ) (hc : 0 ≤ c) :
    Bound H Φ c ↔ Bound S Φ c := by
  constructor
  · intro h X Y hx hy
    unfold S
    rw [mul_add]
    exact add_le_add (h X Y hx hy) (h Y X hy hx)
  intro h X Y hx hy
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (c * S d X Y)).const_add (c * H d X Y)
  rw [zero_mul,add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => approximation hΦ hc h n hx hy)

end

section
variable {Φ : Mat d →ₗ[ℂ] Mat e}

def ratios (D : (n : ℕ) → Mat n → Mat n → ℝ) (Φ : Mat d →ₗ[ℂ] Mat e) : Set ℝ :=
  insert 0 {r : ℝ | ∃ X Y : Mat d, X.PosDef ∧ Y.PosDef ∧ X.trace = 1 ∧ Y.trace = 1 ∧
    X ≠ Y ∧ r = D e (Φ X) (Φ Y) / D d X Y}

lemma ratio_bound {D : (n : ℕ) → Mat n → Mat n → ℝ}
    (hp : ∀ X Y : Mat d, density X → density Y → X ≠ Y → 0 < D d X Y)
    (hz : ∀ (n) (X : Mat n), D n X X = 0) (c : ℝ) :
    c ∈ upperBounds (ratios D Φ) ↔ 0 ≤ c ∧ Bound D Φ c := by
  constructor
  · intro h
    refine ⟨h (Set.mem_insert 0 _),?_⟩
    intro X Y hx hy
    by_cases he : X = Y
    · rw [he,hz,hz,mul_zero]
    exact (div_le_iff₀ (hp X Y hx hy he)).mp
      (h (Set.mem_insert_of_mem _ ⟨X,Y,hx.1,hy.1,hx.2,hy.2,he,rfl⟩))
  · rintro ⟨hc,h⟩ r (rfl|⟨X,Y,hx,hy,tx,ty,hne,rfl⟩)
    · exact hc
    exact (div_le_iff₀ (hp X Y ⟨hx,tx⟩ ⟨hy,ty⟩ hne)).mpr
      (h X Y ⟨hx,tx⟩ ⟨hy,ty⟩)

lemma same_bounds [NeZero d] (hΦ : hiaiRuskaiIsChannel Φ) :
    upperBounds (ratios H Φ) = upperBounds (ratios S Φ) := by
  have hp : ∀ X Y : Mat d, density X → density Y → X ≠ Y → 0 < H d X Y :=
    fun _ _ hx hy h => input_pos hx hy h
  have sp : ∀ X Y : Mat d, density X → density Y → X ≠ Y → 0 < S d X Y :=
    fun _ _ hx hy h => add_pos (input_pos hx hy h) (input_pos hy hx h.symm)
  have hz (n) (X : Mat n) : H n X X = 0 := by simp [H,hiaiRuskaiEntropy]
  have sz (n) (X : Mat n) : S n X X = 0 := by simp [S,hz]
  ext c
  rw [ratio_bound hp hz,ratio_bound sp sz]
  exact and_congr_right (fun hc => bound_equiv hΦ hc)

lemma same_sup {s t : Set ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (he : upperBounds s = upperBounds t) : sSup s = sSup t := by
  have iff : BddAbove s ↔ BddAbove t := by unfold BddAbove; rw [he]
  by_cases hb : BddAbove s
  · have bt := iff.mp hb
    have us : sSup s ∈ upperBounds s := fun _ h => le_csSup hb h
    have ut : sSup t ∈ upperBounds t := fun _ h => le_csSup bt h
    rw [he] at us
    rw [← he] at ut
    exact le_antisymm (csSup_le hs ut) (csSup_le ht us)
  rw [Real.sSup_of_not_bddAbove hb,Real.sSup_of_not_bddAbove (mt iff.mpr hb)]

theorem contraction [NeZero d] (hΦ : hiaiRuskaiIsChannel Φ) :
    hiaiRuskaiContraction H Φ = hiaiRuskaiContraction S Φ :=
  same_sup ⟨0,Set.mem_insert 0 _⟩ ⟨0,Set.mem_insert 0 _⟩ (same_bounds hΦ)

end

end RelativeContraction
