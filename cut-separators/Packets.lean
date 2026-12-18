module
public import Quarter
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace CutSeparators.Expr
open scoped Classical

private def Same (e : Expr) (Q : List Point) : Prop :=
  ∃ f, ∀ p ∈ Q, e.pick p = f

private theorem Same.sub {e : Expr} {Q T : List Point} (h : Same e Q) (s : T.Sublist Q) :
    Same e T := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun p hp => hf p (s.subset hp)⟩

private def mass : Expr → List Point → ℕ
  | leaf _, _ => 0
  | plus l r, Q => l.mass Q + r.mass Q
  | min l r, Q => if l.mass Q + r.mass Q = 0 then (if Same (.min l r) Q then 0 else 1)
                    else 2*(l.mass Q + r.mass Q)

private theorem settled (e : Expr) (Q : List Point) (h : e.mass Q = 0) : Same e Q := by
  induction e with
  | leaf a => exact ⟨a, fun _ _ => rfl⟩
  | plus l r il ir =>
    rw [mass] at h
    obtain ⟨a,ha⟩ := il (by omega)
    obtain ⟨b,hb⟩ := ir (by omega)
    exact ⟨a+b, fun p hp => by rw [pick, ha p hp, hb p hp]⟩
  | min l r _ _ =>
    rw [mass] at h
    split at h
    · split at h
      · assumption
      · contradiction
    · omega

private theorem mass_bound (e : Expr) (Q : List Point) : e.mass Q ≤ e.count * 2^e.depth := by
  induction e with
  | leaf a => simp [mass, count]
  | plus l r il ir =>
    rw [mass, count, depth, Nat.add_mul]
    exact Nat.add_le_add
      (il.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_left _ _))))
      (ir.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_right _ _))))
  | min l r il ir =>
    have hl := il.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_left l.depth r.depth)))
    have hr := ir.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_right l.depth r.depth)))
    have hp : 0 < 2^max l.depth r.depth := Nat.pow_pos (by decide)
    rw [mass, count, depth, pow_succ, ← Nat.mul_assoc]
    simp only [Nat.add_mul, one_mul]
    split_ifs <;> omega

private theorem settled_min {l r : Expr} {Q : List Point} {a b : Aff}
    (hl : ∀ p ∈ Q, l.pick p = a) (hr : ∀ p ∈ Q, r.pick p = b)
    (h : Fixed Q (a-b)) : Same (.min l r) Q := by
  simp only [Fixed, Aff.eval_sub, sub_nonpos, sub_pos] at h
  rcases h with h | h
  · exact ⟨a,fun p hp => by rw [pick, hl p hp, hr p hp, ite_eq_left (h p hp)]⟩
  · exact ⟨b,fun p hp => by rw [pick, hl p hp, hr p hp, ite_eq_right (h p hp).not_ge]⟩

/-- A packet counts each ready comparison with multiplicity two for each
    enclosing minimum. Its loss pays for newly exposed comparisons too. -/
private theorem packet (e : Expr) (Q : List Point) :
    ∃ F : List Aff, F.length = e.mass Q ∧ ∀ T : List Point, T.Sublist Q →
      2 * e.mass T + tally F (Fixed T) ≤ 2 * e.mass Q := by
  induction e with
  | leaf a => exact ⟨[], rfl, fun T _ => by simp [mass,tally]⟩
  | plus l r il ir =>
    obtain ⟨A,ha,ia⟩ := il
    obtain ⟨B,hb,ib⟩ := ir
    refine ⟨A ++ B, by rw [List.length_append,ha,hb,mass], fun T st => ?_⟩
    rw [tally_append,mass,mass]; have := ia T st; have := ib T st; omega
  | min l r il ir =>
    obtain ⟨A,ha,ia⟩ := il
    obtain ⟨B,hb,ib⟩ := ir
    have mono (T : List Point) (s : T.Sublist Q) :
        2*(l.mass T + r.mass T) + tally (A++B) (Fixed T) ≤ 2*(l.mass Q + r.mass Q) := by
      rw [tally_append]; have := ia T s; have := ib T s; omega
    by_cases hz : l.mass Q + r.mass Q = 0
    · have zero (T : List Point) (s : T.Sublist Q) : l.mass T + r.mass T = 0 := by
        have := mono T s; omega
      by_cases u : Same (.min l r) Q
      · refine ⟨[], by rw [mass,ite_eq_left hz,ite_eq_left u]; rfl, fun T st => ?_⟩
        rw [mass, ite_eq_left (zero T st), ite_eq_left (u.sub st)]; simp [tally]
      obtain ⟨a,la⟩ := settled l Q (by omega)
      obtain ⟨b,rb⟩ := settled r Q (by omega)
      refine ⟨[a-b], by rw [mass,ite_eq_left hz,ite_eq_right u]; rfl, fun T st => ?_⟩
      rw [mass,ite_eq_left (zero T st),mass,ite_eq_left hz,ite_eq_right u]
      by_cases h : Fixed T (a-b)
      · have k := settled_min (l := l) (r := r) (Q := T) (a := a) (b := b)
          (fun p hp => la p (st.subset hp)) (fun p hp => rb p (st.subset hp)) h
        rw [ite_eq_left k]; simp [tally,h]
      · simp [tally,h]; split <;> decide
    · refine ⟨(A++B)++(A++B), by rw [mass, ite_eq_right hz, two_mul, List.length_append,
        List.length_append, ha, hb], fun T st => ?_⟩
      have h := mono T st
      have ht : tally (A++B) (Fixed T) ≤ (A++B).length := List.length_filter_le _ _
      rw [List.length_append,ha,hb] at ht
      rw [tally_append,mass,mass,ite_eq_right hz]
      split_ifs <;> omega

private theorem power_step {a b : ℕ} (ha : 0 < a) (h : 8*b ≤ 7*a) :
    4*(b+1)^32 ≤ (a+1)^32 := by
  have hx : 16*(b+1) ≤ 15*(a+1) := by omega
  have hh := Nat.pow_le_pow_left hx 32
  rw [mul_pow, mul_pow] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 15^32 by decide)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 15^32*4 ≤ 16^32 by decide)).trans hh

private theorem pack_bound (e : Expr) (Q : List Point) (h : (Q.map e.pick).Nodup) :
    Q.length ≤ (e.mass Q + 1)^32 := by
  by_cases hz : e.mass Q = 0
  · obtain ⟨a,ha⟩ := settled e Q hz
    rw [hz]; simp only [zero_add,one_pow]
    match Q with
    | [] => exact Nat.zero_le _
    | [_] => exact le_rfl
    | x::y::xs =>
      have ne := (List.nodup_cons.mp h).1
      exact False.elim (ne (List.mem_cons.mpr (Or.inl ((ha x (by simp)).trans (ha y (by simp)).symm))))
  obtain ⟨F,hf,rate⟩ := packet e Q
  obtain ⟨T,st,len,res⟩ := quarter Q F
  have k := rate T st
  have lower : 8*e.mass T ≤ 7*e.mass Q := by omega
  have dec : e.mass T < e.mass Q := by omega
  have ih := pack_bound e T (h.sublist (st.map e.pick))
  exact len.trans ((Nat.mul_le_mul_left 4 ih).trans (power_step (by omega) lower))
termination_by e.mass Q

/-- A bound on the number of different selected forms, including fixed
    left tie-breaking, independent of addition depth. -/
theorem pick_bound {I : Type} [Fintype I] (e : Expr) (q : I → Point)
    (h : Function.Injective (fun i => e.pick (q i))) :
    Fintype.card I ≤ (e.count * 2^e.depth + 1)^32 := by
  let L := (Finset.univ : Finset I).toList
  have hn : ((L.map q).map e.pick).Nodup := by
    rw [List.map_map]; exact (Finset.nodup_toList _).map h
  have ht := (pack_bound e (L.map q) hn).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (mass_bound e (L.map q)) 1) 32)
  simpa [L] using ht
end CutSeparators.Expr
