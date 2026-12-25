module
public import ParityBill
public import ParityShort
public import ParityPlace
public import ParityDistance

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead
open scoped Classical
noncomputable section
variable {N t : ℕ} {l : List ℕ} {P : Price N}

theorem short_bill (room : inputs N (t::l) < 2^labels N) (total : ∀ f, ∃ d, P f d) :
    ∃ (T : Finset (Group N)) (F : Group N → Ticket N), T.card ≤ labels N + 1 ∧
      T.card % 2 = 1 ∧ bundle N t l P T F ∧ ∑ i ∈ T, extra N t l P (F i) = delta N t l P := by
  obtain ⟨S,F,odd,b,cost⟩ := (total_minima room total).2
  obtain ⟨T,sub,size,par,eq⟩ := shorten S (fun i => (F i).1)
  have h : bundle N t l P T F := ⟨fun i hi => b.1 i (sub hi),fun s => (eq _).trans (b.2 s)⟩
  refine ⟨T,F,size,par.trans odd,h,le_antisymm ?_ ?_⟩
  · exact (sum_le_sum_of_subset sub).trans cost.le
  · exact Nat.sInf_le (s := oddBills N t l P) ⟨T,F,par.trans odd,h,rfl⟩

theorem attain (large : 16 ≤ depth N) (room : inputs N (t::l) < 2^labels N)
    (total : ∀ f, ∃ d, P f d) (g : Mask (labels N)) :
    ∃ F, bundle N t l P (active N g) F ∧
      ∑ i ∈ active N g, (F i).2 = bill N t l P (active N g).card := by
  let S := active N g
  obtain ⟨a,ha⟩ := (total_minima room total).1
  have start : ∃ (T : Finset (Group N)) (F : Group N → Ticket N), T.card ≤ S.card ∧
      T.card % 2 = S.card % 2 ∧ bundle N t l P T F ∧
      ∑ i ∈ T, extra N t l P (F i) = S.card % 2 * delta N t l P := by
    by_cases odd : S.card % 2 = 1
    · obtain ⟨T,F,size,par,b,cost⟩ := short_bill room total
      have ne : ∃ x, g.val x ≠ 1 := by
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
        refine ⟨column N i, ?_⟩
        rw [(mem_filter.mp hi).2]; norm_num
      have dist : 4 * groups N / 11 + 1 ≤ S.card := active_distance large g ne
      have k := (group_bound large).1
      exact ⟨T,F,by omega,par.trans odd.symm,b,by rw [odd,one_mul,cost]⟩
    · have even : S.card % 2 = 0 := by omega
      exact ⟨∅,fun _ => (a,base N t l P),by simp,by simp [even],by simp [bundle],by simp [even]⟩
  obtain ⟨T,F,size,par,b,cost⟩ := start
  obtain ⟨G,hG,charge,eq⟩ := fill_odd S T size par F (a,base N t l P) (extra N t l P)
    (fun z => slot (N:=N) t l z.1) (fun _ => a.sq _)
  have bg : bundle N t l P S G := by
    refine ⟨fun i hi => ?_, fun s => (eq s).trans (b.2 s)⟩
    rcases hG i hi with h | ⟨j,hj,h⟩
    · rw [h]; exact ha
    · rw [h]; exact b.1 j hj
  refine ⟨G,bg,?_⟩
  change (∑ i ∈ S, (G i).2) = bill N t l P S.card
  rw [bundle_cost bg,charge,cost]
  simp [extra,bill]

#check short_bill
#print axioms short_bill
#check attain
#print axioms attain
end
end PartialComposition.Secret.Linear.ParityPrice
