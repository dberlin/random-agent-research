module

public import PachConstant

/-! # Corner supports without a general-position assumption

Full-dimensional colour hulls suffice. A hyperplane can contain selected
points: only a weak supporting inequality is needed for the volume bound. -/

@[expose] public section

namespace PachSelection

open Finset Filter Topology

variable {k : ℕ}

private theorem step_inside {A : Set (PachPoint k)} {p : PachPoint k}
    (hp : p ∈ interior A) (v : PachPoint k) : ∃ t : ℝ, 0 < t ∧ p + t • v ∈ A := by
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    simpa using hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
  exact (eventually_mem_nhdsWithin.and (ht.eventually (mem_interior_iff_mem_nhds.mp hp))).exists

private theorem support_strict {A : Set (PachPoint k)} {p : PachPoint k}
    (hp : p ∈ interior A) {f : PachPoint k →ₗ[ℝ] ℝ} (hf : f ≠ 0) {b : ℝ}
    (h : ∀ x ∈ A, b ≤ f x) : b < f p := by
  obtain ⟨v, hv⟩ : ∃ v, f v < 0 := by
    by_contra! hnone
    apply hf
    ext x
    exact le_antisymm (by simpa using hnone (-x)) (hnone x)
  obtain ⟨t, ht, hm⟩ := step_inside hp v
  have hx := h _ hm
  rw [map_add, map_smul, smul_eq_mul] at hx
  exact hx.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hv))

/-- A rainbow common point forces every linear functional to be minimized
there or above on one entire colour. -/
theorem rainbow_support (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k)
    (hp : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) →
      p ∈ convexHull ℝ (Set.range x)) (f : PachPoint k →ₗ[ℝ] ℝ) :
    ∃ j, ∀ x ∈ Y j, f p ≤ f x := by
  by_contra! h
  choose x hx hlt using h
  have hs : Set.range x ⊆ {z | f z < f p} := by
    rintro _ ⟨j, rfl⟩
    exact hlt j
  exact lt_irrefl (f p) (convexHull_min hs (convex_halfSpace_lt f.isLinear _) (hp x hx))

/-- The other colours admit a common supporting functional at `p`, for each
omitted colour. There is no deletion of facet points or nonconcurrency premise. -/
theorem rainbow_corner_support (hk : 0 < k)
    (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k)
    (hfull : ∀ j, (interior (convexHull ℝ (↑(Y j) : Set (PachPoint k)))).Nonempty)
    (hp : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) →
      p ∈ convexHull ℝ (Set.range x)) (i : Fin (k+1)) :
    ∃ f : PachPoint k →ₗ[ℝ] ℝ, f ≠ 0 ∧ ∀ j, j ≠ i → ∀ x ∈ Y j, f p ≤ f x := by
  classical
  let J := {j : Fin (k+1) // j ≠ i}
  have hcard : Fintype.card J = k := by
    change Fintype.card {j : Fin (k+1) // ¬ j = i} = k
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ hk : 0 < Fintype.card J)
  let S : Set (PachPoint k) := {x | ∃ j : J, x ∈ Y j.val}
  have hS : (interior (convexHull ℝ S)).Nonempty := by
    refine (hfull j₀.val).mono (interior_mono (convexHull_mono ?_))
    exact fun x hx => ⟨j₀, hx⟩
  suffices hnot : p ∉ interior (convexHull ℝ S) by
    obtain ⟨f, hf, hs⟩ := geometric_hahn_banach_of_nonempty_interior_point
      (convex_convexHull ℝ S) hnot hS
    refine ⟨-f.toLinearMap, neg_ne_zero.mpr ?_, fun j hj x hx => neg_le_neg ?_⟩
    · intro he
      apply hf
      ext x
      exact DFunLike.congr_fun he x
    · exact hs _ (subset_convexHull ℝ S ⟨⟨j, hj⟩, hx⟩)
  intro hin
  choose a ha using hfull
  obtain ⟨t, ht, hm⟩ := step_inside hin (-(∑ j : J, (a j.val - p)))
  obtain ⟨ι, hι, w, z, hw, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hm
  change ∀ l, ∃ j : J, z l ∈ Y j.val at hz
  choose col hcol using hz
  let v : J → PachPoint k := fun j => t • (a j.val - p) +
    ∑ l : ι, if col l = j then w l • (z l - p) else 0
  have hv : ∑ j, v j = 0 := by
    simp only [v, sum_add_distrib, ← smul_sum]
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true, smul_sub, sum_sub_distrib, ← sum_smul,
      hw₁, one_smul, hsum, smul_neg]
    abel
  have hlt : Submodule.span ℝ (Set.range v) < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank (R := ℝ) (b := v)
      he.ge (by simpa [PachPoint] using hcard)
    have hbad := Fintype.linearIndependent_iff.mp hli (fun _ => (1 : ℝ)) (by simpa using hv) j₀
    exact one_ne_zero hbad
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  have hkill (j : J) : f (v j) = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hmap]
    exact ⟨v j, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  have force (g : PachPoint k →ₗ[ℝ] ℝ) (hg : g ≠ 0) (hzero : ∀ j, g (v j) = 0) :
      g p < g (a i) := by
    obtain ⟨j, hj⟩ := rainbow_support Y p hp g
    have hstrict : g p < g (a j) :=
      support_strict (ha j) hg (convexHull_min (s := (↑(Y j) : Set (PachPoint k)))
        (t := {x | g p ≤ g x}) (fun _ hx => hj _ hx) (convex_halfSpace_ge g.isLinear _))
    by_cases hji : j = i
    · exact hji ▸ hstrict
    let q : J := ⟨j, hji⟩
    have hpos : 0 < g (v q) := by
      dsimp only [v]
      rw [map_add, map_smul, map_sub, smul_eq_mul, map_sum]
      refine add_pos_of_pos_of_nonneg (mul_pos ht (sub_pos.mpr hstrict)) (sum_nonneg ?_)
      intro l _
      split_ifs with he
      · have hzj := hcol l
        rw [he] at hzj
        rw [map_smul, map_sub, smul_eq_mul]
        exact mul_nonneg (hw l) (sub_nonneg.mpr (hj _ hzj))
      · exact (map_zero g).ge
    exact False.elim ((hzero q).not_gt hpos)
  have h₁ := force f hf hkill
  have h₂ := force (-f) (neg_ne_zero.mpr hf) (by simp [hkill])
  exact h₁.not_ge (by simpa using h₂.le)

private theorem positive_relation (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k)
    (hfull : ∀ j, (interior (convexHull ℝ (↑(Y j) : Set (PachPoint k)))).Nonempty)
    (hp : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) →
      p ∈ convexHull ℝ (Set.range x))
    (f : Fin (k+1) → PachPoint k →ₗ[ℝ] ℝ) (hf : ∀ i, f i ≠ 0)
    (hs : ∀ i j, j ≠ i → ∀ x ∈ Y j, f i p ≤ f i x)
    (c : Fin (k+1) → ℝ) (hc : ∑ i, c i • f i = 0) {b : Fin (k+1)} (hb : 0 < c b) :
    ∀ i, 0 < c i := by
  classical
  choose x hx using hfull
  have ho (i j : Fin (k+1)) (h : j ≠ i) : f i p < f i (x j) :=
    support_strict (hx j) (hf i) (convexHull_min (s := (↑(Y j) : Set (PachPoint k)))
      (t := {z | f i p ≤ f i z}) (fun _ hz => hs i j h _ hz) (convex_halfSpace_ge (f i).isLinear _))
  let g := ∑ i, max (c i) 0 • f i
  have hg : g = ∑ i, max (-c i) 0 • f i := by
    apply sub_eq_zero.mp
    rw [show g = ∑ i, max (c i) 0 • f i from rfl, ← sum_sub_distrib]
    convert hc using 1
    refine sum_congr rfl fun i _ => ?_
    apply LinearMap.ext
    intro z
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← sub_mul,
      show max (c i) 0 - max (-c i) 0 = c i by grind]
  have inc (d : Fin (k+1) → ℝ) (hd : ∀ i, 0 ≤ d i) (j : Fin (k+1)) (hj : d j = 0) :
      (∑ i, d i • f i) p ≤ (∑ i, d i • f i) (x j) := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases he : j = i
    · simp [← he, hj]
    exact mul_le_mul_of_nonneg_left (ho i j he).le (hd i)
  intro a
  by_contra! hbad
  have hne : g ≠ 0 := by
    have hgt : g p < g (x a) := by
      simp only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      apply sum_lt_sum
      · intro i _
        by_cases he : a = i
        · simp [← he, max_eq_right hbad]
        exact mul_le_mul_of_nonneg_left (ho i a he).le (le_max_right _ _)
      · refine ⟨b, mem_univ _, mul_lt_mul_of_pos_left (ho b a ?_) (lt_max_of_lt_left hb)⟩
        intro he
        exact hb.not_ge (he ▸ hbad)
    intro he
    simp [he] at hgt
  obtain ⟨j, hj⟩ := rainbow_support Y p hp (-g)
  have hstrict : (-g) p < (-g) (x j) :=
    support_strict (hx j) (neg_ne_zero.mpr hne) (convexHull_min
      (s := (↑(Y j) : Set (PachPoint k))) (t := {z | (-g) p ≤ (-g) z})
      (fun _ hz => hj _ hz) (convex_halfSpace_ge (-g).isLinear _))
  apply hstrict.not_ge
  apply neg_le_neg
  rcases le_total (c j) 0 with h | h
  · exact inc (fun i => max (c i) 0) (fun _ => le_max_right _ _) j (max_eq_right h)
  · rw [hg]
    exact inc (fun i => max (-c i) 0) (fun _ => le_max_right _ _) j (max_eq_right (neg_nonpos.mpr h))

/-- Normalize the supporting forms to a balanced frame. A mixed-sign dependence
would give a single form nondecreasing at every interior representative,
contradicting the common-point property applied with its sign reversed. -/
theorem rainbow_corner_frame (hk : 0 < k) (Y : Fin (k+1) → Finset (PachPoint k))
    (p : PachPoint k)
    (hfull : ∀ j, (interior (convexHull ℝ (↑(Y j) : Set (PachPoint k)))).Nonempty)
    (hp : ∀ x : Fin (k+1) → PachPoint k, (∀ j, x j ∈ Y j) →
      p ∈ convexHull ℝ (Set.range x)) :
    ∃ a : Fin (k+1) → PachPoint k →ₗ[ℝ] ℝ, (∑ i, a i) = 0 ∧
      (∀ i : Fin (k+1), LinearIndependent ℝ (fun j : {j : Fin (k+1) // j ≠ i} => a j.val)) ∧
      ∀ i j, j ≠ i → ∀ z ∈ Y j, a i p ≤ a i z := by
  classical
  choose f hf hs using rainbow_corner_support hk Y p hfull hp
  have hdep : ¬ LinearIndependent ℝ f := by
    intro h
    have hdim := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_linearMap_self, finrank_euclideanSpace,
      Fintype.card_fin] at hdim
    omega
  have pos := positive_relation Y p hfull hp f hf hs
  have flip (d : Fin (k+1) → ℝ) (hd : ∑ b, d b • f b = 0) :
      ∑ b, (-d b) • f b = 0 := by
    apply LinearMap.ext
    intro z
    have h := DFunLike.congr_fun hd z
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h ⊢
    simp only [neg_mul, sum_neg_distrib, h, neg_zero]
  obtain ⟨w, hw, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨c, hc, hpos⟩ : ∃ c : Fin (k+1) → ℝ, ∑ i, c i • f i = 0 ∧ ∀ i, 0 < c i := by
    rcases hj.lt_or_gt with h | h
    · have hn := flip w hw
      exact ⟨fun i => -w i, hn, pos _ hn (neg_pos.mpr h)⟩
    · exact ⟨w, hw, pos _ hw h⟩
  refine ⟨fun i => c i • f i, hc, ?_, fun i l h z hz =>
    mul_le_mul_of_nonneg_left (hs i l h z hz) (hpos i).le⟩
  intro i
  apply Fintype.linearIndependent_iff.mpr
  intro u hu l
  let d (b : Fin (k+1)) := if h : b ≠ i then u ⟨b,h⟩ * c b else 0
  have di : d i = 0 := by simp [d]
  have hd : ∑ b, d b • f b = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun b => b ≠ i)]
    have hz : (∑ b : {b : Fin (k+1) // ¬ b ≠ i}, d b.val • f b.val) = 0 :=
      sum_eq_zero fun b _ => by simp [d, b.property]
    rw [hz, add_zero]
    convert hu using 1
    refine sum_congr rfl fun b _ => ?_
    simp [d, b.property, smul_smul]
  have hzero : d l.val = 0 := by
    rcases lt_trichotomy (d l.val) 0 with h | h | h
    · have hn := flip d hd
      exact ((pos _ hn (neg_pos.mpr h) i).ne (by simp [di])).elim
    · exact h
    · exact ((pos _ hd h i).ne di.symm).elim
  have hmul : u l * c l.val = 0 := by simpa [d, l.property] using hzero
  exact (mul_eq_zero.mp hmul).resolve_right (hpos _).ne'

end PachSelection
