import MereCover
import Spectrum

/-! Small representation floors: from the actual XOR matrix to a covering flat
through every sum, with no counting or intrinsic rank assumptions. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n s : ℕ}

private def fiber (D : Space n) (a z : Cube n) (Y : Finset (Cube n)) :=
  univ.filter fun t => inc D t + a + z ∈ Y

private lemma fiber_piece (f : Cube n → ℝ) (X Y : Finset (Cube n))
    (D : Space n) (a z : Cube n) (hx : ∀ x, x+a ∈ D → x ∈ X) :
    ((fiber D a z Y).card : ℝ) * sp (fun t => f (inc D t + z)) ≤
      2 ^ dim D * (tbl f X Y).rank := by
  let T := fiber D a z Y
  let row (t : Cube (dim D)) : X := ⟨inc D t + a,hx _ (by
    rw [add_assoc,add_self_cube,add_zero]; exact inc_mem _ _)⟩
  let col (v : T) : Y := ⟨inc D v + a + z,(mem_filter.mp v.property).2⟩
  let g := fun t => f (inc D t + z)
  have e : (Matrix.of fun (t : Cube (dim D)) (v : T) => g (t+v.val)) =
      (tbl f X Y).submatrix row col := by
    ext t v
    simp only [Matrix.of_apply, Matrix.submatrix_apply, g, map_add, tbl, row, col]
    rw [← add_assoc,add_add_add_comm (inc D t) a (inc D v.val) a,add_self_cube,add_zero]
  have h := fiber_rank g T
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Matrix.rank_submatrix_le _ _ _))
    (by positivity))

/-- Price a flat using any collection of representations on that piece.
The column map need not account for the other pieces of the cover. -/
theorem piece_charge (f : Cube n → ℝ) (X Y S : Finset (Cube n))
    (D : Space n) (a z : Cube n) (hx : ∀ x, x+a ∈ D → x ∈ X)
    (hs : ∀ x ∈ S, x+a ∈ D ∧ x+z ∈ Y) :
    (S.card : ℝ) * localSp f (perp D) z ≤ 2 ^ dim D * (tbl f X Y).rank := by
  have sub : S ⊆ (fiber D a z Y).image (fun t => inc D t + a) := by
    intro x h
    obtain ⟨hm, hy⟩ := hs x h
    rw [← inc_range D] at hm
    obtain ⟨t,ht⟩ := hm
    have e : inc D t + a = x := by rw [ht,add_assoc,add_self_cube,add_zero]
    exact mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by rw [e]; exact hy⟩, e⟩
  have hc := (card_le_card sub).trans card_image_le
  unfold localSp
  rw [perp_perp]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
    (fiber_piece f X Y D a z hx)

private lemma some_fiber (X Y : Finset (Cube n)) (D : Fin s → Space n) (a : Fin s → Cube n)
    (hx : ∀ x ∈ X, ∃ i, x+a i ∈ D i) (hs : 1 ≤ s) (z : Cube n) :
    ∃ i, ((X.filter fun x => x+z ∈ Y).card : ℝ) ≤ (s:ℝ) * (fiber (D i) (a i) z Y).card := by
  classical
  let T (i) := fiber (D i) (a i) z Y
  let B (i) := (T i).image (fun t => inc (D i) t + a i)
  have sub : X.filter (fun x => x+z ∈ Y) ⊆ univ.biUnion B := by
    intro x h
    obtain ⟨hx',hy⟩ := mem_filter.mp h
    obtain ⟨i,hi⟩ := hx x hx'
    rw [← inc_range (D i)] at hi
    obtain ⟨t,ht⟩ := hi
    have e : inc (D i) t + a i = x := by rw [ht,add_assoc,add_self_cube,add_zero]
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨t,
      mem_filter.mpr ⟨mem_univ _,by rw [e]; exact hy⟩,e⟩⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (T i).card)
    ⟨⟨0,hs⟩,mem_univ _⟩
  have e := (card_le_card sub).trans ((card_biUnion_le).trans
    (sum_le_sum (s := univ) fun j hj => show (B j).card ≤ (T i).card from
      card_image_le.trans (hi j hj)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  exact ⟨i,by exact_mod_cast e⟩

/-- **Small representation floors.** The only inputs are a nonzero label, an
actual union of affine row pieces, the column set, and the representation floor. -/
theorem small_floor (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let r := (tbl f X Y).rank
    let M := (s:ℝ) * r / δ
    let w := max 1 ⌊logb 2 (s / δ)⌋₊
    logb 2 (sp f) ≤ 1 + logb 2 M + 2*w*(24*logb 2 (3*M) + 48*w + 1) := by
  intro r M w
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hm : 1 ≤ M := (le_div_iff₀ hδ).mpr (by nlinarith)
  apply mere_cover f hf (show 1 ≤ w from le_max_left _ _) hm
  intro z
  obtain ⟨i,hi⟩ := some_fiber X Y D a (fun x hx => (pieces x).mp hx) hs z
  let A := D i
  let t : ℝ := (fiber A (a i) z Y).card
  have lo : δ * 2^n ≤ s*t := (floor z).trans hi
  have up : t ≤ 2^dim A := by
    rw [← card_cube]; exact Nat.cast_le.mpr (card_le_univ (fiber A (a i) z Y))
  have eq : (2:ℝ)^n = 2^dim (perp A) * 2^dim A := by rw [← pow_add,add_comm,dim_perp]
  have cw : (2:ℝ)^dim (perp A) ≤ s / δ := by
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^dim A by positivity)
    rw [eq] at lo
    linarith only [lo,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) s)]
  have hd := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) cw
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at hd
  refine ⟨perp A,(Nat.le_floor hd).trans (le_max_right _ _),?_⟩
  have charge := fiber_piece f X Y A (a i) z (fun x hx => (pieces x).mpr ⟨i,hx⟩)
  let σ := sp (fun x => f (inc A x + z))
  have hσ : (σ:ℝ) ≤ M := by
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^n by positivity)
    have h2 : (2:ℝ)^dim A ≤ 2^n := pow_le_pow_right₀ (by norm_num) (dim_le A)
    change t * σ ≤ (2:ℝ)^dim A * r at charge
    linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg (α := ℝ) σ),
      mul_le_mul_of_nonneg_left charge (Nat.cast_nonneg (α := ℝ) s),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (s:ℝ)*r by positivity)]
  unfold localSp
  rw [perp_perp]
  exact hσ

/-- An absolute constant for the big-O formulation, also for nonconstant floors. -/
theorem small_floor_product (f : Cube n → ℝ) (hf : f ≠ 0) (X Y : Finset (Cube n))
    (D : Fin s → Space n) (a : Fin s → Cube n) (hs : 1 ≤ s)
    (pieces : ∀ x, x ∈ X ↔ ∃ i, x+a i ∈ D i)
    {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1)
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    logb 2 (sp f) ≤ 195 * logb 2 (2*s/δ) * logb 2 (2*s*(tbl f X Y).rank/δ) := by
  let r : ℝ := (tbl f X Y).rank
  let M := (s:ℝ) * r / δ
  let w := max 1 ⌊logb 2 (s / δ)⌋₊
  have hr : 1 ≤ r := by unfold r; exact_mod_cast (spectral_entropy_rank f hf X Y hδ h1 floor).1
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hd : 1 ≤ s / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hle : s / δ ≤ M := by unfold M; gcongr; nlinarith
  have hm := hd.trans hle
  have hp : 0 < M := by linarith
  let A := logb 2 (2*s/δ)
  let B := logb 2 (2*s*r/δ)
  have ea : A = 1 + logb 2 (s/δ) := by
    unfold A; rw [mul_div_assoc, logb_mul (by norm_num) (by positivity),logb_self_eq_one (by norm_num)]
  have eb : B = 1 + logb 2 M := by
    unfold B M; rw [mul_assoc,mul_div_assoc,logb_mul (by norm_num) (by positivity),
      logb_self_eq_one (by norm_num)]
  have ha : 1 ≤ A := by rw [ea]; linarith [logb_nonneg (by norm_num : (1:ℝ)<2) hd]
  have hab : A ≤ B := by rw [ea,eb]; gcongr; norm_num
  have hw : (w:ℝ) ≤ A := by
    unfold w; rw [Nat.cast_max,Nat.cast_one]; apply max_le ha
    exact (Nat.floor_le (logb_nonneg (by norm_num) hd)).trans (by linarith)
  have h3 : logb 2 (3*M) ≤ 2*B := by
    have e : logb 2 3 ≤ 2 := by
      have e := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<3)
        (by norm_num : (3:ℝ) ≤ 2^2)
      exact e.trans_eq (by rw [logb_pow,logb_self_eq_one (by norm_num)]; norm_num)
    rw [logb_mul (by norm_num) hp.ne']; linarith
  have h := small_floor f hf X Y D a hs pieces hδ h1 floor
  change logb 2 (sp f) ≤ 1 + logb 2 M + 2*w*(24*logb 2 (3*M) + 48*w + 1) at h
  change _ ≤ 195*A*B
  have aux : 24*logb 2 (3*M) + 48*w + 1 ≤ 97*B := by linarith
  linarith only [h,eb,mul_le_mul_of_nonneg_left aux (show 0 ≤ 2*(w:ℝ) by positivity),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ B by linarith)]

end
end AffineCoverRank.Flats
