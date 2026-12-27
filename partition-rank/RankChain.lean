module

public import RankCredits

@[expose] public section
noncomputable section
namespace Anchor
open Classical Finset Real

variable {I X Y : Type*} [Fintype X] [Fintype I]

def pattern (f : X → I → Y) (s : Finset I) (x : X) : s → Y := fun i => f x i.val

def fiber (f : X → I → Y) (s : Finset I) (x : X) : Finset X :=
  univ.filter fun y => pattern f s y = pattern f s x

def mass (f : X → I → Y) (d : X → ℝ) (s : Finset I) (x : X) := ∑ y ∈ fiber f s x, d y

theorem mem (f : X → I → Y) (s : Finset I) (x y : X) :
    y ∈ fiber f s x ↔ ∀ i ∈ s, f y i = f x i := by
  simp [fiber,pattern,funext_iff]

theorem inside (f : X → I → Y) (s : Finset I) (x : X) : x ∈ fiber f s x := by simp [mem]

theorem positive (f : X → I → Y) (d : X → ℝ) (hd : ∀ x, 0 < d x) (s : Finset I) (x : X) :
    0 < mass f d s x := sum_pos (fun y _ => hd y) ⟨x,inside f s x⟩

theorem conditional (f : X → I → Y) (inj : Function.Injective f)
    (d : X → ℝ) (hd : ∀ x, 0 < d x) (s : Finset I) (i : I) (hi : i ∉ s) (a : X) :
    ∑ x ∈ fiber f (univ.erase i) a, mass f d (insert i s) x / mass f d s x ≤ 1 := by
  let t := fiber f (univ.erase i) a
  let g := fiber f (insert i s)
  have agree (x) (hx : x ∈ t) (j : I) (ne : j ≠ i) : f x j = f a j :=
    (mem f _ _ _).mp hx j (by simp [ne])
  have equal (x) (hx : x ∈ t) : fiber f s x = fiber f s a := by
    ext y
    rw [mem,mem]
    apply forall_congr'; intro j
    apply forall_congr'; intro hj
    rw [agree x hx j (by rintro rfl; contradiction)]
  have dis : (t : Set X).PairwiseDisjoint g := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro z zx zy
    apply ne; apply inj; funext j
    by_cases e : j = i
    · exact ((mem f _ _ _).mp zx j (by simp [e])).symm.trans ((mem f _ _ _).mp zy j (by simp [e]))
    · exact (agree x hx j e).trans (agree y hy j e).symm
  have incl : t.biUnion g ⊆ fiber f s a := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy
    rw [← equal x hx,mem]
    exact fun j hj => (mem f _ _ _).mp h j (mem_insert_of_mem hj)
  have eq (x) (hx : x ∈ t) : mass f d (insert i s) x / mass f d s x =
      (∑ y ∈ g x, d y) / mass f d s a := by simp only [mass,equal x hx,g]
  rw [sum_congr rfl eq]
  simp only [div_eq_mul_inv]
  rw [← sum_mul,← sum_biUnion dis,← div_eq_mul_inv,div_le_iff₀ (positive f d hd s a),one_mul]
  exact sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => (hd x).le)

def Mode (f : X → I → Y) (w : X → ℝ) (m : I → X → X) :=
  ∀ i x y, y ∈ fiber f (univ.erase i) x → m i y = m i x ∧
    m i x ∈ fiber f (univ.erase i) x ∧ w y ≤ w (m i x)

def charge (m : I → X → X) (w : X → ℝ) (i : I) (x : X) :=
  if m i x = x then 0 else w x

theorem increment (f : X → I → Y) (inj : Function.Injective f)
    (d : X → ℝ) (hd : ∀ x, 0 < d x) (s : Finset I) (i : I) (hi : i ∉ s)
    (w : X → ℝ) (nn : ∀ x, 0 ≤ w x) (m : I → X → X) (hm : Mode f w m) :
    2 * log 2 * (∑ x, charge m w i x) ≤
      ∑ x, w x * (log (mass f d s x) - log (mass f d (insert i s) x)) := by
  let u := univ.erase i
  let q := pattern f u
  have cover (x : X) (hx : x ∈ univ) : q x ∈ univ.image q := mem_image_of_mem _ hx
  rw [mul_sum,← sum_fiberwise_of_maps_to cover (fun x => 2 * log 2 * charge m w i x)]
  conv => rhs; rw [← sum_fiberwise_of_maps_to cover]
  apply sum_le_sum
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  let t := fiber f u a
  have ma : m i a ∈ t := (hm i a a (inside f u a)).2.1
  let p := fun x => mass f d (insert i s) x / mass f d s x
  have h := modal t p w (m i a) ma (fun x _ => div_pos (positive f d hd _ _) (positive f d hd _ _))
    (conditional f inj d hd s i hi a) (fun x _ => nn x) (fun x hx => (hm i a x hx).2.2)
  have cost : ∑ x ∈ t, charge m w i x = (∑ x ∈ t, w x) - w (m i a) := by
    have eq (x) (hx : x ∈ t) : charge m w i x = w x - if m i a = x then w x else 0 := by
      rw [charge,(hm i a x hx).1]; split <;> simp
    rw [sum_congr rfl eq,sum_sub_distrib,sum_ite_eq_of_mem _ _ w ma]
  change ∑ x ∈ t, 2 * log 2 * charge m w i x ≤ ∑ x ∈ t, _
  rw [← mul_sum,cost]
  apply h.trans
  apply sum_le_sum
  intro x _
  unfold p
  rw [log_div (positive f d hd _ _).ne' (positive f d hd _ _).ne',neg_sub]

theorem entropy (f : X → I → Y) (inj : Function.Injective f)
    (d : X → ℝ) (hd : ∀ x, 0 < d x) (w : X → ℝ) (nn : ∀ x, 0 ≤ w x)
    (m : I → X → X) (hm : Mode f w m) :
    2 * log 2 * (∑ i, ∑ x, charge m w i x) ≤
      ∑ x, w x * (log (∑ y, d y) - log (d x)) := by
  have step (s : Finset I) : 2 * log 2 * (∑ i ∈ s, ∑ x, charge m w i x) ≤
      ∑ x, w x * (log (∑ y, d y) - log (mass f d s x)) := by
    induction s using Finset.induction_on with
    | empty => simp [mass,fiber,pattern,funext_iff]
    | insert i s hi ih =>
      rw [sum_insert hi,mul_add]
      apply (add_le_add (increment f inj d hd s i hi w nn m hm) ih).trans
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => le_of_eq (by ring)
  have e (x) : fiber f univ x = {x} := by
    ext y; rw [mem]; simp [← funext_iff,inj.eq_iff]
  simpa [mass,e] using step univ

end Anchor
end
