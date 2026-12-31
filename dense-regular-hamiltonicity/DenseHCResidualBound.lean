module

public import DenseHCResidual

@[expose] public section

namespace DenseHC.Factor.Assign
open Finset
open scoped Classical

variable {I V : Type} [Fintype V] {m : Menu V I} {p q r : Labels V I} {b : ℕ}

theorem imbalance_iff : Imbalance p b ↔ ∀ s, excess p s ≤ b := by
  unfold Imbalance excess
  apply forall_congr'
  intro s
  rw [size_nat,size_nat,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype,Fintype.card_subtype,sub_le_iff_le_add,add_comm (b : ℝ)]
  norm_cast

theorem errors_bound (f g : V → I) (s : Finset I) :
    size (fun i => f i ∈ s) ≤ size (fun i => g i ∈ s) + errors f g := by
  apply size_union_le
  intro i hi
  by_cases e : f i = g i
  · exact Or.inl (e ▸ hi)
  · exact Or.inr e

theorem excess_bound (p q : Labels V I) (s : Finset I) :
    excess p s ≤ excess q s + changes p q := by
  unfold excess changes
  linarith only [errors_bound p.row q.row s,errors_bound q.col p.col s,errors_symm q.col p.col]

theorem cut_closed (legal : LegalAssignment m q) {s : Finset I}
    (closed : ∀ a ∈ s, ∀ b, residual m p a b → b ∈ s) : excess p s ≤ excess q s := by
  apply sub_le_sub
  · exact size_mono fun i hi => closed _ hi _ (Or.inl ⟨i,rfl,legal.1 i⟩)
  · exact size_mono fun i hi => closed _ hi _ (Or.inr ⟨i,rfl,legal.2 i⟩)

variable [Fintype I]

noncomputable def potential (p : Labels V I) := ∑ i, max (net p i) 0

omit [Fintype V] in
theorem potential_positive (p : Labels V I) : 0 ≤ potential p :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem excess_sum (p : Labels V I) (s : Finset I) :
    excess p s = ∑ i, if i ∈ s then net p i else 0 := by
  have rows := size_fibers (V := V) (fun _ => True) p.row (fun a => a ∈ s)
  have cols := size_fibers (V := V) (fun _ => True) p.col (fun a => a ∈ s)
  simp only [true_and] at rows cols
  rw [excess,rows,cols,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ s
  · simp only [ite_eq_left h]
    rfl
  · simp [h]

theorem excess_le (p : Labels V I) (s : Finset I) : excess p s ≤ potential p := by
  rw [excess_sum]
  apply sum_le_sum
  intro i _; split <;> first | exact le_max_left _ _ | exact le_max_right _ _

theorem peak {s : Finset I} (inS : ∀ i, 0 < net p i → i ∈ s)
    (outS : ∀ i ∈ s, ¬ net p i < 0) : potential p = excess p s := by
  rw [excess_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]; exact max_eq_left (le_of_not_gt (outS i hi))
  · rw [ite_eq_right hi]; exact max_eq_right (le_of_not_gt fun h => hi (inS i h))

theorem peak_set (p : Labels V I) : ∃ s, potential p = excess p s := by
  refine ⟨univ.filter fun i => 0 < net p i,peak (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) ?_⟩
  exact fun i hi => not_lt.mpr (mem_filter.mp hi).2.le

theorem potential_order (p : Labels V I) : potential p ≤ Nat.card V := by
  obtain ⟨s,eq⟩ := peak_set p
  rw [eq,excess]
  exact (sub_le_self _ (size_nonneg _)).trans (size_le _)

theorem potential_change (p q : Labels V I) : potential p ≤ potential q + changes p q := by
  obtain ⟨s,eq⟩ := peak_set p
  rw [eq]
  exact (excess_bound p q s).trans (add_le_add (excess_le _ _) le_rfl)

theorem augment_of_better (legal : LegalAssignment m q) (better : potential q < potential p) :
    ∃ f, Augment m p f := by
  obtain ⟨S,reach,all,closed⟩ := reached_cut m p
  by_contra missing
  have eq : potential p = excess p S := by
    apply peak all
    intro i hi neg
    obtain ⟨a,f,pos,hf,_,_⟩ := reach i hi
    exact missing ⟨f,a,i,pos,neg,hf⟩
  exact (not_lt_of_ge (eq.le.trans ((cut_closed legal closed).trans (excess_le _ _)))) better

omit [Fintype V] in
theorem unit_change {a c : I} (pos : 0 < net p a) (neg : net p c < 0)
    (shift : ∀ s, excess q s = excess p s + ind (c ∈ s) - ind (a ∈ s)) :
    potential q + 1 = potential p := by
  have gap : ∀ X Y : V → Prop, 0 < size X - size Y → 1 ≤ size X - size Y := by
    intro X Y h
    rw [size_nat,size_nat,sub_pos] at h
    rw [le_sub_iff_add_le,size_nat,size_nat]
    have le := Nat.succ_le_of_lt (Nat.cast_lt.mp h)
    rw [Nat.succ_eq_add_one,add_comm] at le
    exact_mod_cast le
  have up : 1 ≤ net p a := gap _ _ pos
  have down : net p c ≤ -1 := by
    unfold net at neg ⊢
    linarith only [gap (p.Y c) (p.X c) (by linarith)]
  have distinct : a ≠ c := fun e => (not_lt_of_ge (e ▸ pos.le)) neg
  have eq : ∀ i, max (net q i) 0 + ind (a = i) = max (net p i) 0 := by
    intro i
    have h : net q i = net p i + ind (c = i) - ind (a = i) := by
      have e := shift {i}
      simp only [excess,mem_singleton] at e
      exact e
    rw [h]
    by_cases e : a = i
    · subst i
      simp only [ind,ite_true,ite_eq_right distinct.symm,add_zero]
      rw [max_eq_left (by linarith : 0 ≤ net p a - 1),max_eq_left pos.le]; ring
    by_cases f : c = i
    · subst i
      simp only [ind,ite_true,ite_eq_right e,sub_zero,add_zero]
      rw [max_eq_right (by linarith : net p c + 1 ≤ 0),max_eq_right neg.le]
    · simp [ind,e,f]
  have one : ∑ i, ind (a = i) = 1 := by simp [ind]
  unfold potential
  rw [← one,← sum_add_distrib]
  exact sum_congr rfl fun i _ => eq i

end DenseHC.Factor.Assign
