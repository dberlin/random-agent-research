module
public import TapeMaximum
import ExecutionArithmetic

@[expose] public section
namespace ThresholdCounting.TapeConsumer.Validation
open AnsweringTape Counted ProductPanel Finset

variable {v d : ℕ} (r : AnsweringTape.Record v d) (p : ℕ)

abbrev rows := ord r.count
abbrev cells (i : Fin r.count) := ord (r.terms i)

theorem large : 2 ≤ r.length p :=
  tis_two (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p)

theorem count_bound : (rows r).items.length ≤ r.length p :=
  tis_ko (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p)

theorem v_bound : v ≤ r.length p := by
  exact (Fintype.card_fin v).ge.trans
    (tis_io (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p))

theorem bits : tableBits r.table r.threshold ≤ 2 * r.length p :=
  tis_bits (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p)

/-- The whole product fits in a linear number of bits, even before
rejection. No estimate in terms of the accepted maximum is needed here. -/
theorem product_bound : r.width ≤ 2^(4*r.length p) := by
  have total : ∑ i, r.widths i ≤ 2*r.length p :=
    (widths_sum_le r.table r.threshold).trans (bits r p)
  have hk := count_bound r p
  rw [Order.length,Fintype.card_fin] at hk
  calc
    _ ≤ ∏ i, 2^(r.widths i+2) := Finset.prod_le_prod fun _ _ => le_two_pow_self _
    _ = 2^(∑ i, (r.widths i+2)) := prod_pow_eq_pow_sum ..
    _ ≤ _ := by
      apply pow_le_pow_of
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      omega

abbrev setup := csetup (ord v).items.length (letters v) (ord v) (rows r) (cells r) r.table r.threshold

theorem setup_cost : (setup r).cost ≤ (r.length p)^60 := by
  have big := large r p
  have nv : (ord v).items.length ≤ r.length p := by
    rw [Order.length,Fintype.card_fin]; exact v_bound r p
  have bound := csetup_cost (letters v) (ord v) (rows r) (cells r) r.table r.threshold
    (tis_letters (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p))
    (tis_js (fair v) (letters v) (ord v) (rows r) (cells r) r.table r.threshold (eps p))
  have hv := (bits r p).trans (show 2*r.length p ≤ r.length p ^ 2 by
    rw [sq]; exact Nat.mul_le_mul_right _ big)
  exact bound.trans (ExecutionArithmetic.tables big nv le_rfl (count_bound r p) le_rfl
    (Nat.zero_le _) hv (Nat.zero_le _)).2.2.1

def factor (x : ℕ × ℕ) := naddc x.2 2

def compute : Counted ℕ := do
  let data ← setup r
  cprodM factor data

theorem compute_val : (compute r).val = r.width := by
  simp only [compute,bind_val,setup,csetup_val,cprodM_val,List.map_map,Function.comp_def]
  exact (rows r).prod_eq (fun i => r.widths i + 2)

theorem compute_cost : (compute r).cost ≤ (r.length p)^60 +
    r.length p * (opB (4*r.length p) + opB (4*r.length p)) := by
  let G := 4*r.length p
  have t : 2 ≤ 2^G := (show 2 ≤ G by unfold G; have := large r p; omega).trans (le_two_pow_self G)
  have each (x : ℕ × ℕ) (h : x ∈ (setup r).val) : x.2+2 ≤ 2^G := by
    rw [setup,csetup_val] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have hi := (width_le_tableV r.table r.threshold i).trans
      ((tableV_le r.table r.threshold i).trans (bits r p))
    change widths r.table r.threshold i + 2 ≤ 2^G
    refine le_trans ?_ (le_two_pow_self G)
    unfold G
    have := large r p
    omega
  have prod : ((setup r).val.map fun x => (factor x).val).prod ≤ 2^G := by
    rw [← cprodM_val]
    exact (compute_val r).le.trans (product_bound r p)
  have cost := cprodM_cost factor (setup r).val
    (fun x h => opCost_nat ((Nat.le_add_right x.2 2).trans (each x h)) t)
    (fun x _ => (by decide : 1 ≤ 2).trans (Nat.le_add_left 2 x.2)) each prod
  have count : (setup r).val.length ≤ r.length p := by
    rw [setup,csetup_val,List.length_map]; exact count_bound r p
  exact Nat.add_le_add (setup_cost r p) (cost.trans (Nat.mul_le_mul_right _ count))

end ThresholdCounting.TapeConsumer.Validation
