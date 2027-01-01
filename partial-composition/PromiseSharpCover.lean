module

public import PromiseSharpVisible

@[expose] public section
noncomputable section
namespace PartialComposition.Sharp
open Finset MajoritySeed Unbounded.PromiseCode
open scoped Classical
variable {G : ℕ}

abbrev Prefix (G : ℕ) := Message (size (dim (100*G) (counts (G:=G))))
abbrev Data (G : ℕ) := Fin G → Index (100*G) → ℝ

def prefixAt (i : Fin G) (x : Letters G) : Prefix G := padded (see (some i)) x

lemma prefix_eq {i : Fin G} {x y : Letters G} (same : prefixAt i x = prefixAt i y)
    (j : Fin G) (le : j ≤ i) : x j = y j := by
  by_contra no
  exact partial_ne (T:=see (some i)) ⟨j,(see_some i j).mpr le,no⟩ same

variable (E : Concrete G) (t : Data G)

def bright (i : Fin G) : Finset (Prefix G) := univ.filter fun z => rho G <
  |corr (word (encode (E.frame.columns (some i))) z) (t i)|

def dark : Finset (Letters G) := univ.filter fun x => ∀ i, |score E t x i| ≤ rho G

def group (i : Fin G) (z : Prefix G) : Finset (Letters G) := univ.filter fun x =>
  prefixAt i x = z ∧ ∀ j, i < j → |score E t x j| ≤ rho G

lemma eps_scale (G : ℕ) : eps (100*G) = (scale G ^ 30)⁻¹ := by rw [eps,scale,inv_pow]

lemma bright_bound (unit : ∀ i j, |t i j| ≤ 1) (i : Fin G) :
    ((bright E t i).card:ℝ) ≤ 2*scale G ^ 16 := by
  let : Nonempty (Index (100*G)) := ⟨⟨0,by positivity⟩⟩
  have h := Nat.zero_lt_of_lt i.isLt
  have p := scale_pos G
  have big := scale_min h
  have gp : 2*eps (100*G) ≤ rho G ^ 2 := by
    rw [eps_scale,rho,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← div_eq_inv_mul,
      le_div_iff₀ (by positivity)]
    calc
      _ ≤ scale G * ((scale G^8)^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = scale G^17 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  let c := fun z : ↥(bright E t i) => encode (E.frame.columns (some i)) z.val
  have cross (x y : ↥(bright E t i)) (ne : x ≠ y) : |corr (word c x) (word c y)| ≤ eps (100*G) :=
    E.frame.coherence (some i) x.val y.val (fun e => ne (Subtype.ext e))
  have large (x : ↥(bright E t i)) : rho G ≤ |corr (word c x) (t i)| :=
    (mem_filter.mp x.property).2.le
  have a := visible_count c (t i) (unit i) (by unfold rho; positivity) (by unfold eps; positivity)
    gp cross large
  rw [Fintype.card_coe,rho,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_mul] at a
  exact a

lemma group_common (i : Fin G) (z : Prefix G) (x y : ↥(group E t i z)) (j : Fin G)
    (lt : j.val < i.val+1) : x.val j = y.val j := by
  have a := (mem_filter.mp x.property).2.1
  have b := (mem_filter.mp y.property).2.1
  exact prefix_eq (a.trans b.symm) j (Nat.le_of_lt_succ lt)

lemma cover (x : Letters G) : x ∈ dark E t ∨ ∃ i, ∃ z ∈ bright E t i, x ∈ group E t i z := by
  by_cases d : ∀ i, |score E t x i| ≤ rho G
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,d⟩)
  let S := univ.filter fun i => rho G < |score E t x i|
  push Not at d
  obtain ⟨i,hi⟩ := d
  have non : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let l := S.max' non
  have lit : rho G < |score E t x l| := (mem_filter.mp (max'_mem S non)).2
  refine Or.inr ⟨l,prefixAt l x,mem_filter.mpr ⟨mem_univ _,lit⟩,
    mem_filter.mpr ⟨mem_univ _,rfl,?_⟩⟩
  intro j hj
  exact le_of_not_gt fun bad => hj.not_ge (le_max' S j (mem_filter.mpr ⟨mem_univ _,bad⟩))

lemma cover_sum (f : Letters G → ℝ) (nn : ∀ x, 0 ≤ f x) :
    ∑ x, f x ≤ (∑ x ∈ dark E t, f x) + ∑ i, ∑ z ∈ bright E t i, ∑ x ∈ group E t i z, f x := by
  let term := fun (S : Finset (Letters G)) x => if x ∈ S then f x else 0
  have eq (S : Finset (Letters G)) : ∑ x ∈ S, f x = ∑ x, term S x := by
    unfold term; rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  have an (S) (x) : 0 ≤ term S x := by unfold term; split; exact nn x; exact le_rfl
  rw [eq (dark E t)]
  simp_rw [eq (group E t _ _)]
  simp_rw [sum_comm (s:=bright E t _) (t:=univ)]
  rw [sum_comm (f:=fun i x => ∑ z ∈ bright E t i, term (group E t i z) x),← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rcases cover E t x with a|⟨i,z,hz,hx⟩
  · exact le_add_of_le_of_nonneg (le_of_eq (by simp [term,a])) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => an _ _)
  apply le_add_of_nonneg_of_le (an _ _) _
  apply le_trans _ (single_le_sum (f:=fun j => ∑ w ∈ bright E t j, term (group E t j w) x)
    (fun _ _ => sum_nonneg fun _ _ => an _ _) (mem_univ i))
  apply le_trans _ (single_le_sum (f:=fun w => term (group E t i w) x) (fun _ _ => an _ _) hz)
  exact le_of_eq (by simp [term,hx])

end PartialComposition.Sharp
