import SenderPlacement

/-! Deterministic placement for the height-four control refinement. Conflict
neighbours are removed from the unused suffix, not from an already installed
program. Thus the number and order of logical cells do not change. -/
namespace DepthThree.Sender.Placement
open Finset
noncomputable section

variable {n h : ℕ} {w : ℕ → ℕ} {U : Finset (Fin n)} {d : Fin n → ℕ} {L : List Slot}

def Packed.Avoids (p : Packed U d w L) (bad : Fin n → Finset (Fin n)) : Prop :=
  ∀ i ∈ p.roots 0, ∀ j ∈ p.roots 0, i < j → j ∉ bad i

private lemma window (a : Slot) (ha : a.port.owner = some 0) :
    a.width w = w 0 / 20 := by
  cases a with
  | mk port read => cases port <;> simp_all [Port.owner, Slot.width]

/-- A quarter-width surcharge suffices for conflicts. Only outer slots pay
it, but a uniform upper bound simplifies the spacing invariant. -/
theorem install_avoiding (d : Fin n → ℕ) (bad : Fin n → Finset (Fin n))
    (L : List Slot) (ready : Ready w L) (U : Finset (Fin n))
    (small : ∀ i ∈ U, (bad i).card ≤ w 0 / 80) (room : 5 * bill w L ≤ 4 * U.card) :
    ∃ p : Packed U d w L, p.Avoids bad := by
  induction L generalizing U with
  | nil =>
    let p : Packed U d w [] := ⟨∅,fun _ => const 1,empty_subset _,by simp,by simp⟩
    exact ⟨p,by simp [Packed.Avoids,Packed.roots,p]⟩
  | cons a L ih =>
    let b := a.width w
    change 5 * (b + bill w L) ≤ 4 * U.card at room
    have pos : 0 < b := ready a (by simp)
    let A := (U.sort.take b).toFinset
    let B := (U.sort.drop b).toFinset
    have split : U = A ∪ B := by
      unfold A B
      rw [← List.toFinset_append, List.take_append_drop]
      ext; simp
    have lt : ∀ i ∈ A, ∀ j ∈ B, i < j := by
      have pw := U.sortedLT_sort.pairwise
      rw [← List.take_append_drop b (U.sort (· ≤ ·)), List.pairwise_append] at pw
      exact fun i hi j hj => pw.2.2 i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
    have dis : Disjoint A B := disjoint_left.mpr fun i hi hj => (lt i hi i hj).false
    have card : A.card = b := by
      unfold A
      rw [List.toFinset_card_of_nodup U.sortedLT_sort.nodup.take, List.length_take,
        length_sort, min_eq_left (by omega)]
    obtain ⟨i,hi,best⟩ := exists_min_image A d (card_pos.mp (card.symm ▸ pos))
    let ban := if a.port.owner = some 0 then bad i else ∅
    have cost : 4 * ban.card ≤ b := by
      unfold ban
      split
      next owner =>
        have cap := small i (split.symm ▸ mem_union_left B hi)
        have eq : b = w 0 / 20 := window a owner
        omega
      next => simp
    have rest : 5 * bill w L ≤ 4 * (B \ ban).card := by
      have eq : U.card = A.card + B.card := congrArg Finset.card split |>.trans (card_union_of_disjoint dis)
      have bound := le_card_sdiff ban B
      omega
    have sub : B \ ban ⊆ U := sdiff_subset.trans (split.symm ▸ subset_union_right)
    obtain ⟨p,avoid⟩ := ih (fun s hs => ready s (List.mem_cons_of_mem _ hs)) (B \ ban)
      (fun j hj => small j (sub hj)) rest
    have tail : p.chosen ⊆ B := p.kept.trans sdiff_subset
    have ni : i ∉ p.chosen := fun e => disjoint_left.mp dis hi (tail e)
    let c := Function.update p.code i a
    have ce : ∀ j ∈ p.chosen, c j = p.code j := fun j hj =>
      Function.update_of_ne (show j ≠ i from fun e => ni (e ▸ hj)) ..
    have head : c i = a := Function.update_self ..
    let q : Packed U d w (a :: L) := ⟨insert i p.chosen,c,by
      exact insert_subset (split.symm ▸ mem_union_left B hi) (p.kept.trans sub),by
      rw [sort_insert _ (fun j hj => (lt i hi j (tail hj)).le) ni, List.map_cons,
        List.map_congr_left (g := p.code) (fun j hj => ce j (by simpa using hj)), p.order,head],by
      rw [sum_insert ni, head, split, sum_union dis]
      apply Nat.add_le_add
      · exact le_trans (le_of_eq (by rw [sum_const,card,smul_eq_mul,mul_comm]))
          (sum_le_sum (fun j hj => best j hj))
      · exact le_trans (le_of_eq (sum_congr rfl (fun j hj => by rw [ce j hj])))
          (p.cheap.trans (sum_le_sum_of_subset sdiff_subset))⟩
    refine ⟨q, ?_⟩
    intro x hx y hy xy
    obtain ⟨hx,ox⟩ := mem_filter.mp hx
    obtain ⟨hy,oy⟩ := mem_filter.mp hy
    change (c x).port.owner = some 0 at ox
    change (c y).port.owner = some 0 at oy
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hx with rfl|hx
      · exact (lt_irrefl _ xy).elim
      · exact (not_lt_of_ge (lt _ hi _ (tail hx)).le xy).elim
    rcases mem_insert.mp hx with rfl|hx
    · rw [head] at ox
      simpa only [ban,ite_eq_left ox] using (mem_sdiff.mp (p.kept hy)).2
    · rw [ce _ hx] at ox
      rw [ce _ hy] at oy
      exact avoid x (mem_filter.mpr ⟨hx,ox⟩) y (mem_filter.mpr ⟨hy,oy⟩) xy

/-- The degree sum pays for an initial deletion of at most one eighth of
all sites. Subsequent deletions are charged to their particular outer slots. -/
theorem physical_avoiding (g : G) (d : Fin n → ℕ) (bad : Fin n → Finset (Fin n))
    (hh : 2 ≤ h) (shape : Fits (allowance h) h w)
    (wide : 40 ≤ w 0) (fits : w 0 ≤ n) (stock : 249*n ≤ 250*U.card)
    (budget : 8 * (∑ i ∈ U, (bad i).card) ≤ n * (w 0 / 80 + 1)) :
    ∃ V ⊆ U, ∃ p : Packed V d w (script g (n/w 0) h w), p.Avoids bad := by
  let V := U.filter fun i => (bad i).card ≤ w 0 / 80
  have sub : V ⊆ U := filter_subset _ _
  have bound : (U \ V).card * (w 0 / 80 + 1) ≤ ∑ i ∈ U, (bad i).card := by
    calc
      _ = ∑ _i ∈ U \ V, (w 0 / 80 + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ U \ V, (bad i).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hu,hv⟩ := mem_sdiff.mp hi
        exact Nat.lt_of_not_ge fun e => hv (mem_filter.mpr ⟨hu,e⟩)
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have few : 8 * (U \ V).card ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos (w 0 / 80))
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 8 bound).trans budget
  rw [card_sdiff_of_subset sub] at few
  refine ⟨V,sub,install_avoiding d bad _ ?_ V (fun i hi => (mem_filter.mp hi).2) ?_⟩
  · intro s hs
    simp only [script,List.mem_append,List.mem_singleton] at hs
    rcases hs with rfl|hs
    · exact Nat.zero_lt_one
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hs
    rcases List.mem_append.mp hj with hr|hc
    · apply ready_switch h j.val wide _ s hr
      intro a ha
      rw [List.mem_singleton.mp ha]
      change 0 < w 0 / 20
      omega
    · apply ready_switch h j.val wide _ s hc
      intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · exact ready_forest shape (h-1) 0 _ (by omega) _ ha
      · rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_lt_one
  · rw [script,bill_append,bill_one]
    have billBound := bill_many (fun j : Fin (n / w 0) => cell h w j.val)
      (b := 12 * (w 0 / 20)) (fun a => (cell_bill hh w a.val).le)
    apply le_trans (Nat.mul_le_mul_left 5 (Nat.add_le_add_left billBound 1))
    have cost : 20 * (n / w 0 * (w 0 / 20)) ≤ n := by
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ (Nat.mul_div_le (w 0) 20)).trans (Nat.div_mul_le_self n (w 0))
    rw [mul_left_comm (n / w 0) 12]
    omega

end
end DepthThree.Sender.Placement
