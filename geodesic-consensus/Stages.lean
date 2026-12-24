module

public import Batch

@[expose] public section

namespace GeodesicConsensus
open Finset Real
open scoped Classical
noncomputable section

def batches (u : ℕ) := 2^27*scale u*(u+1)
def amplificationCost (u : ℕ) := batches u*(depth u+signCost u)
def stageCost (u : ℕ) := amplificationCost u + 192*signCost u

lemma depth_pos (u : ℕ) : 0 < depth u := by unfold depth scale; positivity

lemma batch_capacity (u : ℕ) :
    4+2*log ((depth u:ℝ)+4) < ↑(batches u*depth u)*(sparseRate u/256) := by
  have big : (depth u:ℝ)+4 ≤ 2^(20+4*u) := by
    have e := reset_capacity u
    have bound : depth u ≤ signCost u := by
      unfold signCost
      have h : 1 ≤ scale u := by have := scale_lower u; omega
      nlinarith [Nat.mul_le_mul_left (depth u+1) h]
    have small : depth u + 4 ≤ 2^(20+4*u) := by have := scale_lower u; omega
    exact_mod_cast small
  have logcap := Real.log_le_log (by positivity) big
  rw [Real.log_pow] at logcap
  push_cast at logcap
  have top : log ((depth u:ℝ)+4) ≤ 20+4*u := by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),show (0:ℝ) ≤ u by positivity]
  have h : (1:ℝ) ≤ depth u := by exact_mod_cast (show 1 ≤ depth u from depth_pos u)
  have p := scale_pos u
  refine lt_of_lt_of_le (b := 128*((u:ℝ)+1)) (by linarith [show (0:ℝ) ≤ u by positivity]) ?_
  unfold batches sparseRate signCost
  push_cast
  field_simp
  nlinarith

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  {owner : J → Option I} {orig : Word I → Word J} {f : Word J → Bool} {d : Bool}
  {C : Set (Word I)} {k K u n : ℕ} {c : ℝ} {s : Slice owner orig} {mark : Word J}

namespace Source
variable (src : Source owner orig f C K u c)
include src

lemma run (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (start : floorMass u/4 ≤ density (s.high f C k)) (j : ℕ) :
    ∃ t : Slice owner orig, t.Pays mark (n+j*(depth u+signCost u)) ∧ floorMass u ≤ density (t.live f d) ∧
      Progress u (j*depth u) (density (s.high f C k)) (density (t.high f C k)) := by
  induction j with
  | zero => simp only [zero_mul,add_zero]; exact ⟨s,paid,live,le_rfl,Or.inr (by simp)⟩
  | succ j ih =>
    obtain ⟨v,pv,lv,prog⟩ := ih
    obtain ⟨t,pt,lt,step⟩ := src.batch pv lv (start.trans prog.1)
    rw [Nat.succ_mul,Nat.succ_mul,← add_assoc]
    exact ⟨t,pt,lt,prog.trans step⟩

lemma amplify (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (start : floorMass u/4 ≤ density (s.high f C k)) :
    ∃ t : Slice owner orig, t.Pays mark (n+amplificationCost u) ∧ floorMass u ≤ density (t.live f d) ∧
      1-floorMass u/16 ≤ density (t.high f C k) := by
  obtain ⟨t,pt,lt,inc,last⟩ := src.run paid live start (batches u)
  refine ⟨t,pt,lt,?_⟩
  by_contra! small
  have lhs := (potential_range start (inc.trans_lt small)).1
  have rhs := (potential_range (start.trans inc) small).2
  linarith [last.resolve_left (not_le.mpr small),batch_capacity u]

/-- Each nonterminal pass raises a threshold witnessed from one original
low start. No path can reach the (K+1)-st threshold. -/
theorem stages (fuel : ℕ) {s : Slice owner orig} {k n : ℕ} (room : K < k+fuel)
    (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (start : floorMass u/4 ≤ density (s.high f C k)) :
    ∃ t : Slice owner orig, t.fixed = univ ∧ t.Pays mark (n+fuel*stageCost u) ∧ ∃ x, x ∈ t.live f d := by
  induction fuel generalizing s k n with
  | zero =>
    have none (x) : x ∉ s.high f C k := by
      intro hx
      have e := Reached.bound hx (K := K) (by rintro _ ⟨z,hz,rfl⟩; exact src.low z hz)
      omega
    have zero : density (s.high f C k) = 0 := by simp [density,none]
    linarith [floorMass_pos u]
  | succ fuel ih =>
    obtain ⟨v,pv,lv,hv⟩ := src.amplify paid live start
    rcases src.finish pv lv hv with done | next
    · obtain ⟨t,all,pt,good⟩ := done
      refine ⟨t,all,pt.mono ?_,good⟩
      rw [Nat.succ_mul fuel (stageCost u)]; unfold stageCost; omega
    · obtain ⟨w,pw,lw,hw⟩ := next
      obtain ⟨t,all,pt,good⟩ := ih (s := w) (k := k+1) (by omega) pw lw hw
      refine ⟨t,all,pt.mono ?_,good⟩
      rw [Nat.succ_mul fuel (stageCost u)]; unfold stageCost; omega

omit src [Fintype I] [DecidableEq J] in
lemma unpaid (owner : J → Option I) (orig : Word I → Word J) (mark : Word J) :
    (Slice.start owner orig).Pays mark 0 := by
  refine ⟨∅,by simp,empty_subset _,?_,fun _ => false,?_⟩ <;> simp [Slice.start,bits]

/-- Initial signed pins do not change the original low-start population.
Rank zero on its projection suffices, even if every live word is outside it. -/
theorem prescribeFrom (paid : s.Pays mark n) (live : floorMass u ≤ density (s.live f d))
    (enough : floorMass u/4 ≤ c) :
    ∃ (P : Finset I) (a : Word I), P.card ≤ n+(K+1)*stageCost u ∧
      f (fun j => if j ∈ bits owner Pᶜ then mark j else orig a j) = d := by
  have seed : floorMass u/4 ≤ density (s.high f C 0) := by
    have ext : (Slice.start owner orig).Extends s := by simp [Slice.Extends,Slice.start,bits]
    refine le_trans ?_ (ext.high src.base)
    refine (enough.trans src.mass).trans (fair_mono fun x => bit_mono ?_)
    intro hx
    change Reached f (orig '' C) (bits owner ∅) 0 (orig x)
    rw [show bits owner ∅ = ∅ by simp [bits]]
    exact initial.mpr ⟨⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨t,all,⟨P,hp,_,ok,a,signed⟩,x,hx⟩ := src.stages (K+1) (k := 0) (d := d)
    (by omega) paid live seed
  refine ⟨P,a,hp,?_⟩
  have eq : (fun j => if j ∈ bits owner Pᶜ then mark j else orig a j) = t.read x := by
    funext j
    split
    · rename_i hj
      exact (ok j (by rw [all]; simpa [bits] using hj) x).symm
    · rename_i hj
      cases e : owner j with
      | none =>
        rw [t.free j (by simp [bits,e])]
        exact src.base.exterior j (by simp [bits,e]) _ _
      | some i =>
        have hi : i ∈ P := by simpa [Slice.owned e] using hj
        exact (signed j ((Slice.owned e _).mpr hi) x).symm
  rw [eq]; exact hx

/-- Without preliminary pins there is no extra charge. -/
theorem prescribe (mark : Word J) (live : floorMass u ≤ density {x | f (orig x) = d})
    (enough : floorMass u/4 ≤ c) :
    ∃ (P : Finset I) (a : Word I), P.card ≤ (K+1)*stageCost u ∧
      f (fun j => if j ∈ bits owner Pᶜ then mark j else orig a j) = d := by
  simpa only [zero_add] using src.prescribeFrom (d := d) (unpaid owner orig mark) live enough

end Source
end
end GeodesicConsensus
