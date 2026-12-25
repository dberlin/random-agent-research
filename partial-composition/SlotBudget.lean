module
public import SlotScale
public import SlotShape
public import SlotRadius
public import SlotSign
public import LinearDyadic

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Unbounded
open scoped Classical
noncomputable section
variable {N u v t : ℕ} {l p : List ℕ}

def pools (N t : ℕ) := 2^(2*bits N + 12 + groups N/(384*2^t))
def symbols (N t : ℕ) := 2^(2*min t (bits N)+23)

def bill (N : ℕ) (l : List ℕ) :=
  (l.length+2)*(8*bits N+50) + (l.map (fun j => groups N / (384 * 2^j))).sum

theorem full_price (N t : ℕ) : groups N ≤ sdeg (ordinary _)
    (gate (Fin (pools N t)) (Group N) (Fin (symbols N t))) := by
  let _ : Nonempty (Group N) := Fin.pos_iff_nonempty.mp (by unfold groups; positivity)
  let _ : Nonempty (Fin (symbols N t)) := Fin.pos_iff_nonempty.mp (by unfold symbols; positivity)
  obtain ⟨a,r,ha,hm,room,hr,reach,many⟩ := radius (N:=N) (t:=t)
  have h := sign_gate (G:=Group N) (A:=Fin (symbols N t)) (S:=Fin (pools N t)) ha hm
    (by rw [Fintype.card_fin]; exact room) hr reach (by rw [Fintype.card_fin,Fintype.card_fin]; exact many)
  rwa [Fintype.card_fin] at h

theorem letters (N t : ℕ) : symbols N t ≤ alphabet t / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  rw [symbols,← pow_succ,alphabet]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bill_step (N t : ℕ) (l : List ℕ) :
    2^bill N l * pools N t * (groups N * symbols N t) ≤ 2^bill N (t::l) := by
  rw [pools,groups,symbols,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simp only [bill,List.length_cons,List.map_cons,List.sum_cons,groups]
  simp only [Nat.add_mul,one_mul]
  omega

private theorem overhead (large : 32 ≤ depth N) (e : plan N = p ++ l ++ [u,v]) :
    128 * ((l.length+2)*(8*bits N+50)) ≤ budget N ∧
    128 * (p.length * (8*bits N+50)) ≤ budget N := by
  have len := (plan_spec (N:=N) (by omega)).2.1
  simp only [e,List.length_append,List.length_cons,List.length_nil] at len
  have h := (scale_room large).2
  constructor <;> exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) h

theorem small_bill (large : 32 ≤ depth N) (e : plan N = p ++ l ++ [u,v])
    (ord : l.Pairwise (· < ·)) (low : ∀ j ∈ l, 4 ≤ j) : bill N l ≤ 3 * budget N / 4 := by
  have h := (overhead large e).1
  have k := (scale_room large).1
  have tax := tax_sum (k:=groups N) ord low
  unfold bill
  norm_num at tax
  omega

private theorem cheap_prefix {b : ℕ} (h : ∀ j ∈ p, j ≤ b) : p.sum ≤ p.length * b := by
  induction p with
  | nil => simp
  | cons j p ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp h
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]; have := ih rest; omega

/-- Before the small-alphabet tail, the accumulated tax vanishes. Once a
    small alphabet occurs, the remaining stages consume little of the budget. -/
theorem capacity (large : 32 ≤ depth N) (e : plan N = p ++ (t::l) ++ [u,v])
    (ord : (p ++ (t::l)).Pairwise (· < ·)) (base : budget N ≤ 32*u) :
    2^bill N l * pools N t ≤ weight (bits N) (l ++ [u,v]) := by
  have large' : 16 ≤ depth N := by omega
  obtain ⟨_,_,_,lb,_,total,_⟩ := plan_spec large'
  rw [e] at total lb
  have low (j) (hj : j ∈ t::l) : 4 ≤ j :=
    lb j (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hj))))
  obtain ⟨_,sorted,cross⟩ := List.pairwise_append.mp ord
  have cost : bill N (t::l) ≤ (l ++ [u,v]).length * bits N + (l ++ [u,v]).sum := by
    by_cases big : bits N ≤ t
    · have tax := tax_sum (k:=groups N) sorted (t:=bits N) (by
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact big
        exact big.trans (List.pairwise_cons.mp sorted |>.1 i hi).le)
      have z : groups N / (192 * 2^bits N) = 0 := by
        apply Nat.div_eq_of_lt; unfold groups; have : 0 < 2^bits N := by positivity
        omega
      rw [z] at tax
      have h := (overhead large e).1
      unfold bill; rw [List.sum_append]; simp only [List.sum_cons,List.sum_nil]; omega
    · have small := small_bill large e sorted low
      have extra := (overhead large e).2
      have cheap : p.sum ≤ p.length * bits N := by
        exact cheap_prefix fun i hi => (cross i hi t List.mem_cons_self).le.trans (by omega)
      have step := Nat.mul_le_mul_left p.length (show bits N ≤ 8*bits N+50 by omega)
      simp only [List.length_append,List.length_cons,List.length_nil,List.sum_append,
        List.sum_cons,List.sum_nil,Nat.add_mul,one_mul,zero_mul] at total ⊢
      have cur := (overhead large e).1
      have single := Nat.le_mul_of_pos_left (8*bits N+50) (show 0 < (t::l).length+2 by omega)
      omega
  have slot : 2^bill N l * pools N t ≤ 2^bill N (t::l) :=
    (Nat.le_mul_of_pos_right _ (show 0 < groups N * symbols N t by unfold groups symbols; positivity)).trans
      (bill_step N t l)
  apply slot.trans
  rw [weight_dyadic]
  apply Nat.pow_le_pow_right (by decide)
  apply cost.trans
  cases l <;> simp only [List.nil_append,List.cons_append,weightBits] <;> omega

#check capacity
#print axioms capacity
#check full_price
#print axioms full_price
end
end PartialComposition.Secret.Linear.Slot
