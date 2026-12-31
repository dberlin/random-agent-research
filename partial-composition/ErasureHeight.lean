module

public import ErasureRates

@[expose] public section
namespace PartialComposition.Secret.Linear.Erasure
open Slot Filter
variable {N : ℕ}

private lemma chain_sum {l : List ℕ} {t : ℕ}
    (h : (t::l).IsChain (fun a b => 2*b+1 ≤ 3*a)) :
    (t::l).sum + t ≤ t * 2^(t::l).length := by
  induction l generalizing t with
  | nil => simp [Nat.mul_two]
  | cons u l ih =>
    obtain ⟨first,tail⟩ := List.isChain_cons_cons.mp h
    have z := ih tail
    have q := Nat.mul_le_mul_right (2^(u::l).length - 1) (show u ≤ 2*t by omega)
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_assoc] at q
    rw [List.sum_cons,List.length_cons,pow_succ,← Nat.mul_assoc]
    have pos := Nat.le_mul_of_pos_right t (show 0 < 2^(u::l).length by positivity)
    omega

/-- A bounded number of stages cannot spend the budget, even at the
    coordinatewise maximum. The explicit deficit is at most four. -/
theorem height_lower (large : 32 ≤ depth N) : depth N ≤ (plan N).length + 4 := by
  obtain ⟨_,len,head,_,chain,total,_⟩ := plan_spec (N:=N) (by omega)
  have sum : (plan N).sum ≤ 4 * 2^(plan N).length := by
    generalize plan N = p at head chain ⊢
    cases p with
    | nil => contradiction
    | cons t l =>
      simp only [List.head?_cons,Option.some.injEq] at head
      subst t
      exact (Nat.le_add_right _ _).trans (chain_sum chain)
  have room := (scale_room large).2
  have h := Nat.mul_le_mul len (show bits N ≤ 8 * bits N + 50 by omega)
  have nz : Nat.log 2 N ≠ 0 := by intro e; simp [depth,e] at large
  have power : 2^depth N ≤ Nat.log 2 N := Nat.pow_log_le_self 2 nz
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2) large).trans power
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  unfold budget at total room
  omega

theorem height_limit : Tendsto (fun N => (plan N).length) atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [depth_limit.eventually (eventually_ge_atTop (d+32))] with N h
  have := height_lower (N:=N) (by omega)
  omega

private lemma cubic {d : ℕ} (hd : 32 ≤ d) :
    d * ((d+11) * (1 + 4*(d+1))) + 67 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_right d hd,Nat.zero_le (d^3)]

theorem width_exponent (large : 32 ≤ depth N) :
    depth N * (bits N * (plan N).length) ≤ budget N := by
  have p := Nat.mul_le_mul_left (depth N) (Nat.mul_le_mul (bits_bound N)
    (plan_spec (N:=N) (by omega)).2.1)
  have nz : Nat.log 2 N ≠ 0 := by intro e; simp [depth,e] at large
  have b := (cubic large).trans (Nat.pow_log_le_self 2 nz)
  unfold budget
  omega

end PartialComposition.Secret.Linear.Erasure
