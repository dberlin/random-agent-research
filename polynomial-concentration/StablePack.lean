module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace StablePack
open Finset

variable {V : Type*} [DecidableEq V] {j K : ℕ}

/-- Energy of the edges wholly inside `U`. -/
noncomputable def inside (E : Finset (Finset V)) (w : Finset V → ℝ) (U : Finset V) : ℝ :=
  ∑ S ∈ E with S ⊆ U, w S

/-- Incidence counts an edge only once at a given vertex. -/
noncomputable def load (E : Finset (Finset V)) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ S ∈ E with v ∈ S, w S

private theorem cover {X I : Type*} (s t : Finset X) (b : Finset I) (f : X → ℝ)
    (p : X → I → Prop) [∀ i, DecidablePred fun x => p x i]
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) (hp : ∀ x ∈ s, ∃ i ∈ b, p x i) :
    ∑ x ∈ s, f x ≤ ∑ i ∈ b, ∑ x ∈ t with p x i, f x := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hst ?_)
  · apply sum_le_sum
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hp x hx
    calc
      f x = (if p x i then f x else 0) := (ite_eq_left hxi).symm
      _ ≤ _ := single_le_sum (f := fun a => if p x a then f x else 0)
        (fun _ _ => by split; exact hf x (hst hx); exact le_rfl) hi
  · intro x hx _
    exact sum_nonneg fun _ _ => by split; exact hf x hx; exact le_rfl

/-- Insert each vertex into a currently lightest bin. `B` bounds the average
    load, `D` the cost of a single insertion. -/
theorem greedy_bins (hK : 0 < K) (s : Finset V) (v : V → ℝ) {B D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hv : ∀ x, 0 ≤ v x) (hmax : ∀ x, v x ≤ D)
    (ht : ∑ x ∈ s, v x ≤ K * B) :
    ∃ c : V → Fin K, ∀ b, (∑ x ∈ s with c x = b, v x) ≤ B + D := by
  have : NeZero K := ⟨hK.ne'⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => by simpa using add_nonneg hB hD⟩
  | @insert x s hx ih =>
    rw [sum_insert hx] at ht
    have hs : ∑ y ∈ s, v y ≤ K * B := by linarith [hv x]
    obtain ⟨c, hc⟩ := ih hs
    let cost := fun b => ∑ y ∈ s with c y = b, v y
    obtain ⟨a, _, ha⟩ := exists_min_image univ cost univ_nonempty
    have hsum : ∑ b, cost b = ∑ y ∈ s, v y := by
      simp only [cost, sum_filter]
      rw [sum_comm]
      simp
    have hmin : cost a ≤ B := by
      have he : (K : ℝ) * cost a ≤ ∑ b, cost b := by
        simpa [nsmul_eq_mul] using sum_le_sum ha
      rw [hsum] at he
      exact le_of_mul_le_mul_left (he.trans hs) (by exact_mod_cast hK : (0 : ℝ) < K)
    refine ⟨fun y => if y = x then a else c y, fun b => ?_⟩
    simp only [sum_filter, sum_insert hx, ite_true]
    have hold : (∑ y ∈ s, if (if y = x then a else c y) = b then v y else 0) = cost b := by
      unfold cost
      rw [sum_filter]
      exact sum_congr rfl fun y hy => by rw [ite_eq_right (show y ≠ x by rintro rfl; contradiction)]
    rw [hold]
    by_cases hab : a = b
    · subst b
      rw [ite_eq_left rfl]
      linarith [hmax x]
    · rw [ite_eq_right hab, zero_add]
      exact hc b

variable {E : Finset (Finset V)} {w : Finset V → ℝ}

private theorem removal (hw : ∀ S ∈ E, 0 ≤ w S) (R U : Finset V) :
    inside E w R ≤ inside E w (R \ U) + ∑ x ∈ U, load E w x := by
  let s := E.filter (fun S => S ⊆ R)
  let t := E.filter (fun S => S ⊆ R \ U)
  have ht : t ⊆ s := fun S h => by
    obtain ⟨he, hs⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he, hs.trans sdiff_subset⟩
  have hl : ∑ S ∈ s \ t, w S ≤ ∑ x ∈ U, load E w x := by
    apply cover (s \ t) E U w (fun S x => x ∈ S) (sdiff_subset.trans (filter_subset _ _)) hw
    intro S h
    obtain ⟨hs, hn⟩ := mem_sdiff.mp h
    obtain ⟨he, hR⟩ := mem_filter.mp hs
    have hnot : ¬S ⊆ R \ U := fun hh => hn (mem_filter.mpr ⟨he, hh⟩)
    obtain ⟨x, hx, hmiss⟩ := not_subset.mp hnot
    exact ⟨x, by_contra fun hxu => hmiss (mem_sdiff.mpr ⟨hR hx, hxu⟩), hx⟩
  change (∑ S ∈ s, w S) ≤ (∑ S ∈ t, w S) + _
  rw [← sum_sdiff ht, add_comm]
  exact add_le_add_right hl _

/-- Ordered tuples allow repeated colors, so each surviving edge is covered
    even when two of its vertices occupy the same bin. -/
private theorem heavy_union [Fintype V] (hK : 0 < K) (hunif : ∀ S ∈ E, S.card = j)
    (hw : ∀ S ∈ E, 0 ≤ w S) (c : V → Fin K) {D : ℝ} (hD : 0 ≤ D)
    (hc : ∀ b, (∑ x : V with c x = b, load E w x) ≤ D) (R : Finset V) :
    ∃ U ⊆ R, inside E w R ≤ (K : ℝ)^j * inside E w U ∧
      inside E w R ≤ inside E w (R \ U) + j * D := by
  have : NeZero K := ⟨hK.ne'⟩
  let pick := fun t : Fin j → Fin K => R.filter (fun x => c x ∈ univ.image t)
  have hcov : inside E w R ≤ ∑ t, inside E w (pick t) := by
    apply cover _ E univ w (fun S t => S ⊆ pick t) (filter_subset _ _) hw
    intro S hS
    obtain ⟨he, hs⟩ := mem_filter.mp hS
    let e : S ≃ Fin j := equivFinOfCardEq (hunif S he)
    refine ⟨fun i => c (e.symm i), mem_univ _, fun x hx => mem_filter.mpr ⟨hs hx, ?_⟩⟩
    exact mem_image.mpr ⟨e ⟨x, hx⟩, mem_univ _, by simp⟩
  obtain ⟨t, _, hmax⟩ := exists_max_image univ (fun t => inside E w (pick t)) univ_nonempty
  refine ⟨pick t, filter_subset _ _, ?_, (removal hw R (pick t)).trans (add_le_add le_rfl ?_)⟩
  · simpa [Fintype.card_fun, nsmul_eq_mul] using hcov.trans (sum_le_sum hmax)
  · have hcover : ∑ x ∈ pick t, load E w x ≤
        ∑ b ∈ univ.image t, ∑ x : V with c x = b, load E w x := by
      apply cover _ univ _ _ (fun x b => c x = b) (subset_univ _) _
      · exact fun x hx => ⟨c x, (mem_filter.mp hx).2, rfl⟩
      · exact fun _ _ => sum_nonneg fun S hS => hw S (mem_filter.mp hS).1
    have hcard : (univ.image t).card ≤ j := by simpa using (card_image_le (s := univ) (f := t))
    calc
      _ ≤ _ := hcover
      _ ≤ ∑ _b ∈ univ.image t, D := sum_le_sum fun b _ => hc b
      _ = ((univ.image t).card : ℝ) * D := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hD

/-- The last extraction need not reserve a loss allowance. -/
private theorem select {I : Type*} (s : Finset I) (m : Finset V → ℝ)
    (P : Finset V → Prop) {X d : ℝ} (hd : 0 ≤ d)
    (step : ∀ R, X ≤ m R → ∃ U ⊆ R, P U ∧ m R ≤ m (R \ U) + d)
    (R : Finset V) (budget : X + s.card * d ≤ m R + d) :
    ∃ U : I → Finset V, (∀ i ∈ s, U i ⊆ R ∧ P (U i)) ∧
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → Disjoint (U i) (U k) := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => exact ⟨fun _ => ∅, by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one] at budget
    have hX : X ≤ m R := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hd]
    obtain ⟨W, hW, hP, hrem⟩ := step R hX
    obtain ⟨U, hU, hpair⟩ := ih (R \ W) (by linarith)
    have hne : ∀ k ∈ s, k ≠ i := by rintro k hk rfl; contradiction
    have hdis : ∀ k ∈ s, Disjoint W (U k) :=
      fun k hk => disjoint_sdiff.mono_right (hU k hk).1
    refine ⟨fun k => if k = i then W else U k, ?_, ?_⟩
    · intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact ⟨by simpa using hW, by simpa using hP⟩
      · simp only [ite_eq_right (hne k hk)]
        exact ⟨(hU k hk).1.trans sdiff_subset, (hU k hk).2⟩
    · intro k hk' l hl' hkl
      rcases mem_insert.mp hk' with rfl | hk <;> rcases mem_insert.mp hl' with rfl | hl
      · contradiction
      · simpa [hkl.symm] using hdis l hl
      · simpa [hkl] using (hdis k hk).symm
      · simpa [hne k hk, hne l hl] using hpair k hk l hl hkl

variable [Fintype V]

theorem sum_load (hunif : ∀ S ∈ E, S.card = j) (w : Finset V → ℝ) :
    ∑ x, load E w x = (j : ℝ) * ∑ S ∈ E, w S := by
  simp only [load, sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [← sum_filter]
  have hs : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [hs, sum_const, hunif S hS, nsmul_eq_mul]

/-- Any finite indexing type up to the stated size is allowed. Normalizing
    by twice the actual mass avoids an upper bound on that mass. -/
theorem packing_indexed (I : Type*) [Fintype I] {A : ℝ} (hA : 0 < A)
    (hj : 0 < j) (hK : 0 < K) (hunif : ∀ S ∈ E, S.card = j)
    (hw : ∀ S ∈ E, 0 ≤ w S) (hmass : A / 2 ≤ ∑ S ∈ E, w S)
    (hload : ∀ x, load E w x ≤ A / K)
    (hcount : Fintype.card I ≤ K / (4 * j * (j + 1)) + 1) :
    ∃ U : I → Finset V, Pairwise (fun i k => Disjoint (U i) (U k)) ∧
      ∀ i, (U i).Nonempty ∧ A / (4 * (K : ℝ)^j) ≤ inside E w (U i) := by
  let B := 2 * ∑ S ∈ E, w S
  have hAB : A ≤ B := by unfold B; linarith
  have hB : 0 < B := hA.trans_le hAB
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKB : (K : ℝ) * (B / K) = B := mul_div_cancel₀ B hKr.ne'
  have hv : ∀ x, 0 ≤ load E w x :=
    fun _ => sum_nonneg fun S hS => hw S (mem_filter.mp hS).1
  have hmax : ∀ x, load E w x ≤ B / K :=
    fun x => (hload x).trans (div_le_div_of_nonneg_right hAB hKr.le)
  have ht : ∑ x, load E w x ≤ K * ((j : ℝ) * (B / K)) := by
    rw [sum_load hunif, mul_left_comm, hKB]
    exact mul_le_mul_of_nonneg_left (by unfold B; linarith) (Nat.cast_nonneg _)
  obtain ⟨c, hc⟩ := greedy_bins hK univ (load E w) (by positivity) (by positivity) hv hmax ht
  let D := (j : ℝ) * (B / K) + B / K
  have hD : 0 ≤ D := by unfold D; positivity
  let d := (j : ℝ) * D
  have hd : 0 ≤ d := mul_nonneg (Nat.cast_nonneg _) hD
  let P := fun U : Finset V => U.Nonempty ∧ A / (4 * (K : ℝ)^j) ≤ inside E w U
  have step : ∀ R, B / 4 ≤ inside E w R →
      ∃ U ⊆ R, P U ∧ inside E w R ≤ inside E w (R \ U) + d := by
    intro R hR
    obtain ⟨U, hU, hlarge, hloss⟩ := heavy_union hK hunif hw c hD hc R
    have hgood : A / (4 * (K : ℝ)^j) ≤ inside E w U := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * (K : ℝ)^j)).mpr
      linarith
    refine ⟨U, hU, ⟨?_, hgood⟩, hloss⟩
    by_contra hn
    have he : inside E w U = 0 := by
      apply sum_eq_zero
      intro S hS
      obtain ⟨he, hs⟩ := mem_filter.mp hS
      have hjS : S.Nonempty := card_pos.mp (by rw [hunif S he]; exact hj)
      exact (hn (hjS.mono hs)).elim
    exact (not_lt_of_ge hgood) (by rw [he]; positivity)
  let n := K / (4 * j * (j + 1))
  have hn : (n : ℝ) * (4 * j * ((j : ℝ) + 1)) ≤ K := by
    exact_mod_cast Nat.div_mul_le_self K (4 * j * (j + 1))
  have hbudget : (n : ℝ) * d ≤ B / 4 := by
    calc
      _ = (n * (4 * j * ((j : ℝ) + 1))) * (B / K) / 4 := by unfold d D; ring
      _ ≤ (K : ℝ) * (B / K) / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)
      _ = _ := by rw [hKB]
  have hcI : (Fintype.card I : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcount
  have hstart : B / 4 + (univ : Finset I).card * d ≤ inside E w univ + d := by
    have hfull : inside E w univ = B / 2 := by simp [inside, B]
    rw [hfull, card_univ]
    linarith [mul_le_mul_of_nonneg_right hcI hd]
  obtain ⟨U, hU, hp⟩ := select univ (inside E w) P hd step univ hstart
  exact ⟨U, fun i k => hp i (mem_univ _) k (mem_univ _), fun i => (hU i (mem_univ _)).2⟩

/-- A positive layer supplies one more than the requested floor, including
    one nonempty set when the floor vanishes. -/
theorem disjoint_packing {A : ℝ} (hA : 0 < A) (hj : 0 < j) (hK : 0 < K)
    (hunif : ∀ S ∈ E, S.card = j) (hw : ∀ S ∈ E, 0 ≤ w S)
    (hmass : A / 2 ≤ ∑ S ∈ E, w S) (hload : ∀ x, load E w x ≤ A / K) :
    ∃ U : Fin (K / (4 * j * (j + 1)) + 1) → Finset V,
      Pairwise (fun i k => Disjoint (U i) (U k)) ∧
      ∀ i, (U i).Nonempty ∧ A / (4 * (K : ℝ)^j) ≤ inside E w (U i) :=
  packing_indexed _ hA hj hK hunif hw hmass hload (by simp)

/-- At zero mass only the indexed version with possibly empty pieces can
    hold. For zero bins or zero uniformity the natural quotient is zero. -/
theorem packing_floor {A : ℝ} (hunif : ∀ S ∈ E, S.card = j) (hw : ∀ S ∈ E, 0 ≤ w S)
    (hmass : A / 2 ≤ ∑ S ∈ E, w S) (hload : ∀ x, load E w x ≤ A / K) :
    ∃ U : Fin (K / (4 * j * (j + 1))) → Finset V,
      Pairwise (fun i k => Disjoint (U i) (U k)) ∧
      ∀ i, A / (4 * (K : ℝ)^j) ≤ inside E w (U i) := by
  by_cases hA : 0 < A
  · by_cases hz : K = 0 ∨ j = 0
    · have he : K / (4 * j * (j + 1)) = 0 := by rcases hz with h | h <;> simp [h]
      rw [he]
      exact ⟨fun _ => ∅, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    obtain ⟨U, hp, hU⟩ := packing_indexed (Fin (K / (4 * j * (j + 1)))) hA
      (by omega) (by omega) hunif hw hmass hload (by simp)
    exact ⟨U, hp, fun i => (hU i).2⟩
  · refine ⟨fun _ => ∅, fun _ _ _ => by simp, fun _ => ?_⟩
    exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hA) (by positivity)).trans
      (sum_nonneg fun S hS => hw S (mem_filter.mp hS).1)

omit [Fintype V] in
/-- Each block hit by a monomial can be charged to a different vertex. -/
theorem hit_bound {I : Type*} [Fintype I] (B : I → Finset V)
    (hd : Pairwise fun i k => Disjoint (B i) (B k)) (S : Finset V) :
    (univ.filter fun i => ¬Disjoint S (B i)).card ≤ S.card := by
  let H := univ.filter fun i => ¬Disjoint S (B i)
  have hit (i : H) : ∃ x ∈ S, x ∈ B i :=
    not_disjoint_iff.mp (mem_filter.mp i.property).2
  let f : H → S := fun i => ⟨(hit i).choose, (hit i).choose_spec.1⟩
  have hf (i : H) : (f i : V) ∈ B i := (hit i).choose_spec.2
  apply card_le_card_of_injective (f := f)
  intro i k he
  apply Subtype.ext
  by_contra hne
  exact disjoint_left.mp (hd hne) (hf i) (by rw [he]; exact hf k)

/-- For the stable-layer application `t = k + d`. In the large-bin case
    use equally many restrictions per block, discarding the remainder.
    The power inequality has no division by the radius, so includes `h=0`. -/
theorem grouped_packing {A h : ℝ} (t : ℕ) (hA : 0 < A) (hj : 0 < j)
    (hunif : ∀ S ∈ E, S.card = j) (hw : ∀ S ∈ E, 0 ≤ w S)
    (hmass : A / 2 ≤ ∑ S ∈ E, w S) (hload : ∀ x, load E w x ≤ A / K)
    (hradius : 256 * h^2 * (K : ℝ)^j ≤ A) :
    let b := 2 * (t + 1)
    let q := 4 * j * (j + 1) * b
    K < q ∨ ∃ m : ℕ, 0 < m ∧ K < 2 * q * m ∧
      ∃ U : Fin b → Fin m → Finset V, ∃ B : Fin b → Finset V,
        Pairwise (fun i k => Disjoint (B i) (B k)) ∧
        (∀ i, (B i).Nonempty ∧ Pairwise (fun a c => Disjoint (U i a) (U i c))) ∧
        (∀ i a, U i a ⊆ B i ∧ (U i a).Nonempty ∧ 64 * h^2 ≤ inside E w (U i a)) ∧
        (∀ i x, (univ.filter fun a => x ∈ U i a).card ≤ 1) ∧
        ∀ S : Finset V, S.card ≤ t → t + 2 ≤ (univ.filter fun i => Disjoint S (B i)).card := by
  intro b q
  by_cases hsmall : K < q
  · exact Or.inl hsmall
  right
  have hb : 0 < b := by unfold b; positivity
  have hq : 0 < q := by unfold q; positivity
  have hK : 0 < K := hq.trans_le (le_of_not_gt hsmall)
  let m := K / q
  have hm : 0 < m := Nat.div_pos (le_of_not_gt hsmall) hq
  have hsize : K < 2 * q * m := by
    refine (Nat.lt_mul_div_succ K hq).trans_le ?_
    calc
      q * (K / q + 1) ≤ q * (m + m) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hm _)
      _ = 2 * q * m := by ring
  have hnum : Fintype.card (Fin b × Fin m) ≤ K / (4 * j * (j + 1)) + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hn := Nat.mul_div_le (K / (4 * j * (j + 1))) b
    rw [Nat.div_div_eq_div_mul] at hn
    exact hn.trans (Nat.le_succ _)
  obtain ⟨F, hp, hF⟩ := packing_indexed _ hA hj hK hunif hw hmass hload hnum
  let U := fun i a => F (i, a)
  let B := fun i => univ.biUnion (U i)
  have hsub (i a) : U i a ⊆ B i := fun _ hx => mem_biUnion.mpr ⟨a, mem_univ _, hx⟩
  have hpair (i) : Pairwise fun a c => Disjoint (U i a) (U i c) :=
    fun a c hac => hp (show (i, a) ≠ (i, c) from fun e => hac (congrArg Prod.snd e))
  have hblock : Pairwise fun i k => Disjoint (B i) (B k) := by
    intro i k hik
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hp (show (i, a) ≠ (k, c) from fun e => hik (congrArg Prod.fst e))) ha hc
  refine ⟨m, hm, hsize, U, B, hblock, ?_, ?_, ?_, ?_⟩
  · intro i
    let a : Fin m := ⟨0, hm⟩
    exact ⟨(hF (i, a)).1.mono (hsub i a), hpair i⟩
  · intro i a
    refine ⟨hsub i a, (hF (i, a)).1, le_trans ?_ (hF (i, a)).2⟩
    apply (le_div_iff₀ (by positivity : 0 < 4 * (K : ℝ)^j)).mpr
    linarith
  · intro i x
    apply card_le_one.mpr
    intro a ha c hc
    by_contra hne
    exact disjoint_left.mp (hpair i hne) (mem_filter.mp ha).2 (mem_filter.mp hc).2
  · intro S hS
    have hh := (hit_bound B hblock S).trans hS
    have he := card_filter_add_card_filter_not (s := univ) (fun i => Disjoint S (B i))
    rw [card_univ, Fintype.card_fin] at he
    have hmiss : 2 * (t + 1) ≤ (univ.filter fun i => Disjoint S (B i)).card + t :=
      he.ge.trans (Nat.add_le_add_left hh _)
    omega

end StablePack
