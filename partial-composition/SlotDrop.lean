module
public import SlotModel

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section
variable {S G A : Type} [Fintype S] [Fintype G] [Fintype A]
variable {k : ℕ} {M : ℝ}

omit [Fintype S] [Fintype G] [Fintype A] in
private theorem replace_degree (x : Cube (S × G × A)) (i : S)
    {f : Cube (S × G × A) → ℝ} (deg : Deg (ordinary _).coord (k-1) f) :
    Deg (ordinary (G × A)).coord (k-1) (fun y => f (joint (Function.update (atSlot x) i y))) := by
  have coords (a : S × G × A) : Deg (ordinary (G × A)).coord 1
      (fun y => sgn (joint (Function.update (atSlot x) i y) a)) := by
    by_cases e : a.1 = i
    · simp only [joint,e,Function.update_self]; exact Deg.var (x:=(ordinary (G × A)).coord) a.2
    · simp only [joint,Function.update_of_ne e]; exact Deg.constant _
  have h := deg.subst (y:=(ordinary (G × A)).coord)
    (fun y => joint (Function.update (atSlot x) i y)) coords
  rwa [mul_one] at h

/-- A sign separator on one-full versus all-broken tuples would yield a
    bounded cube polynomial with large sensitivity at its maximum. -/
theorem all_drops [Nonempty G] (growth : Growth G A k M) (pos : 0 < M)
    {p : Cube (S × G × A) → ℝ} (deg : Deg (ordinary _).coord (k-1) p)
    (sign : ∀ x b, gate S G A x = some b → 0 < sgn b * p x) :
    ∃ q : Cube S → ℝ, Deg (ordinary S).coord (k-1) q ∧ (∀ y, |q y| ≤ 1) ∧
      q (fun _ => false) = 1 ∧ ∀ i : S, q (fun j => decide (j=i)) ≤ 1-1/M := by
  have neg (x) (h : empty x) : 0 < -p x := by
    simpa [sgn] using sign x false (gate_false.mpr h)
  let E := univ.filter (empty (S:=S) (G:=G) (A:=A))
  have ne : E.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty G›
    exact ⟨fun _ => false,mem_filter.mpr ⟨mem_univ _,fun _ => ⟨i,fun _ => rfl⟩⟩⟩
  obtain ⟨x,hx,maximal⟩ := exists_max_image E (fun z => -p z) ne
  have old := (mem_filter.mp hx).2
  have positive := neg x old
  let f (z) := -p z / (-p x)
  have df : Deg (ordinary _).coord (k-1) f := deg.neg.div _
  have bounds (z) (hz : empty z) : 0 < f z ∧ f z ≤ 1 :=
    ⟨div_pos (neg z hz) positive,(div_le_one positive).mpr
      (maximal z (mem_filter.mpr ⟨mem_univ _,hz⟩))⟩
  have replace (i : S) : ∃ y : Row G A, dead y ∧
      f (joint (Function.update (atSlot x) i y)) ≤ 1-1/M := by
    let U (y : Row G A) := joint (Function.update (atSlot x) i y)
    have same (y) (j : S) (ne : j ≠ i) : atSlot (U y) j = atSlot x j := by
      funext a; simp only [atSlot,U,joint,Function.update_of_ne ne]
    have here (y) : atSlot (U y) i = y := by funext a; simp only [atSlot,U,joint,Function.update_self]
    by_contra! no
    have small (y) (hy : dead y) : |M * (1 - f (U y))| ≤ 1 := by
      have he : empty (U y) := by
        intro j
        by_cases e : j = i
        · rwa [e,here]
        · rw [same _ j e]; exact old j
      have one := (bounds _ he).2
      rw [abs_of_nonneg (mul_nonneg pos.le (sub_nonneg.mpr one)),mul_comm]
      exact (le_div_iff₀ pos).mp (by change 1 - f (U y) ≤ 1/M; linarith [show 1-1/M < f (U y) from no y hy])
    obtain ⟨a,ha⟩ := growth _ (((Deg.constant 1).sub (replace_degree x i df)).smul M) small
    have hit : unique (U (single a)) := ⟨i,a,here _,fun j h => by rw [same _ j h]; exact old j⟩
    have yes : 0 < p (U (single a)) := by simpa [sgn] using sign _ true (gate_true.mpr hit)
    have bad : f (U (single a)) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr yes) positive
    exact (lt_mul_of_one_lt_right pos (show 1 < 1 - f (U (single a)) by linarith)).not_ge ha
  choose y broken low using replace
  let put (z : Cube S) := joint (fun i => if z i then y i else atSlot x i)
  refine ⟨fun z => f (put z),?_,?_,?_,?_⟩
  · have coord (a : S × G × A) : Deg (ordinary S).coord 1 (fun z => sgn (put z a)) := by
      exact affine_bool (fun b => sgn ((if b then y a.1 else atSlot x a.1) a.2)) a.1
    have h := df.subst (y:=(ordinary S).coord) put coord
    rwa [mul_one] at h
  · intro z
    have he : empty (put z) := by
      intro i
      change dead (fun j => (if z i then y i else atSlot x i) j)
      cases z i
      · exact old i
      · exact broken i
    rw [abs_of_pos (bounds _ he).1]; exact (bounds _ he).2
  · exact div_self positive.ne'
  · intro i
    have e : put (fun j => decide (j=i)) = joint (Function.update (atSlot x) i (y i)) := by
      funext a; by_cases h : a.1 = i <;> simp [put,joint,h]
    exact (congrArg f e).trans_le (low i)

#check all_drops
#print axioms all_drops
end
end PartialComposition.Secret.Linear.Slot
