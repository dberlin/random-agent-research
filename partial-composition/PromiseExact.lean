module
public import RailIteration
public import CubeFailures

@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset Unbounded
open scoped Classical
noncomputable section

variable {N d : ℕ} {P : Printed N}

def exactReserve (N : ℕ) := N / (2 * groups N) + 2 * alphabet 4 * groups N ^ (plan N).length

def inexact (P : Printed N) (p : Cube (Fin N) → ℝ) (x : Cube (Fin N)) :=
  ∃ b, P.family.promise x = some b ∧ p x ≠ sgn b

/-- Every fixing off a common reserve contains a coordinate restriction of
    the iterated AND promise. Thus even the polynomial can vary with the fixing. -/
theorem Access.exact_restriction (a : Access N (plan N) P) (large : 16 ≤ depth N) :
    ∃ S : Finset (Fin N), S.card ≤ exactReserve N ∧ ∀ y : Cube (Fin N),
      ∀ (d : ℕ) (p : Cube (Fin N) → ℝ), Deg (ordinary _).coord d p → 4*d < P.width →
      ∃ x, inexact P p x ∧ ∀ i, i ∉ S → x i = y i := by
  let v := valid large
  obtain ⟨len,_,head,_,chain,total,_⟩ := plan_spec large
  obtain ⟨A,inst,f,r,_,_,low,packed⟩ := rail_iteration large v
    (List.ne_nil_of_length_pos len) total.le chain
  obtain ⟨S,size,cover,capture⟩ := row_guard large v 2 head chain total
  refine ⟨S,size,fun y d p deg small => ?_⟩
  let put (x : Cube A) (i : Fin N) :=
    if i ∈ S then decide (∃ j, r.wire j = i.val ∧ x j = true) else y i
  have onS (i : Fin N) (hi : i ∈ S) (x : Cube A) :
      put x i = true ↔ ∃ j, r.wire j = i.val ∧ x j = true := by simp [put,hi]
  have coord (i : Fin N) : Deg (ordinary A).coord 1 (fun x => (ordinary _).coord i (put x)) := by
    change Deg (ordinary A).coord 1 (fun x => sgn (put x i))
    by_cases hi : i ∈ S
    · by_cases h : ∃ j, r.wire j = i.val
      · obtain ⟨j,hj⟩ := h
        have e (x : Cube A) : put x i = x j := by
          apply Bool.eq_iff_iff.mpr
          rw [onS i hi]
          exact ⟨fun ⟨k,hk,hx⟩ => r.inj (hk.trans hj.symm) ▸ hx, fun hx => ⟨j,hj,hx⟩⟩
        simp_rw [e]
        exact Deg.var j
      · have e (x : Cube A) : put x i = false := Bool.eq_false_iff.mpr fun hx => by
          obtain ⟨j,hj,_⟩ := (onS i hi x).mp hx
          exact h ⟨j,hj⟩
        simp_rw [e]
        exact Deg.constant _
    · simp only [put,ite_eq_right hi]; exact Deg.constant _
  have legal (x : Cube A) (b : Bool) (hx : f x = some b) : P.family.promise (put x) = some b := by
    obtain ⟨c,hc,col,uniq⟩ := r.legal x b hx
    rw [P.family.legal]
    refine ⟨(a.unrank c).val,⟨(a.unrank c).property,?_⟩,(a.color c).trans col,?_⟩
    · intro j
      obtain ⟨q,rfl⟩ := a.place.surjective j
      obtain ⟨k,key,hk⟩ := hc q
      have e := (a.key v c q).trans key
      exact (onS _ (cover _ (e.symm ▸ packed k)) x).mpr ⟨k,e.symm,hk⟩
    · intro w hw
      obtain ⟨u,hu⟩ := a.unrank.surjective ⟨w,hw.1⟩
      have val : (a.unrank u).val = w := congrArg Subtype.val hu
      have key (q) : keyAt v (plan N) u q = (P.family.key w (a.place q)).val := by
        rw [← a.key v u q,val]
      have all := capture u (fun q i hi mem => by
        have e : P.family.key w (a.place q) = i := Fin.ext ((key q).symm.trans hi)
        obtain ⟨k,hk,_⟩ := (onS i mem x).mp (e ▸ hw.2 (a.place q))
        exact hk ▸ packed k)
      have eq : u = c := uniq u fun q => by
        obtain ⟨k,hk,onBit⟩ := (onS _ (all q _ (key q)) x).mp (hw.2 _)
        exact ⟨k,(key q).trans hk.symm,onBit⟩
      exact val.symm.trans (congrArg (fun z => (a.unrank z).val) eq)
  by_contra bad
  have pull := deg.subst put coord
  rw [mul_one] at pull
  have bound : udeg (ordinary A) f 0 ≤ d := by
    refine udeg_le ⟨pull,fun x b hx => ?_⟩
    have eq : p (put x) = sgn b := by
      by_contra diff
      exact bad ⟨put x,⟨b,legal x b hx,diff⟩,fun i hi => ite_eq_right hi⟩
    simp [eq]
  have width : P.width = groups N ^ (plan N).length :=
    (Fintype.card_congr ((position N (plan N)).trans a.place)).symm.trans (Fintype.card_fin _)
  exact small.not_ge (width.le.trans (low.trans (Nat.mul_le_mul_left 4 bound)))

theorem Access.exact_failures (a : Access N (plan N) P) (large : 16 ≤ depth N)
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p) (small : 4*d < P.width) :
    2 ^ (N - exactReserve N) ≤ #{x | inexact P p x} := by
  obtain ⟨S,size,cover⟩ := a.exact_restriction large
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le_sub_left size N)).trans
    (cube_failures S (inexact P p) (fun y => cover y d p deg small))

theorem Access.exact_erasure (a : Access N (plan N) P) (large : 16 ≤ depth N)
    (E : Finset (Cube (Fin N))) (few : E.card < 2 ^ (N - exactReserve N))
    {p : Cube (Fin N) → ℝ} (deg : Deg (ordinary _).coord d p)
    (correct : ∀ x ∉ E, ∀ b, P.family.promise x = some b → p x = sgn b) : P.width ≤ 4*d := by
  by_contra! small
  apply (few.trans_le (a.exact_failures large deg small)).not_ge
  apply card_le_card
  intro x hx
  obtain ⟨b,legal,bad⟩ := (mem_filter.mp hx).2
  by_contra outside
  exact bad (correct x outside b legal)

/-- The same witness has linear bounded degree and exact promise degree Θ(width). -/
theorem linear_exact_degree (large : 16 ≤ depth N) :
    ∃ P : Printed N, Nonempty (Access N (plan N) P) ∧ P.width = groups N ^ (plan N).length ∧
      N < 2^68 * bdeg P.family.promise ∧ P.width ≤ 4 * udeg (ordinary _) P.family.promise 0 ∧
      udeg (ordinary _) P.family.promise 0 ≤ P.width := by
  obtain ⟨P,⟨a⟩,width,hard,bounds⟩ := linear_promise_degrees large
  obtain ⟨p,deg,err⟩ := udeg_spec (ordinary _) P.family.promise (le_refl (0 : ℝ))
  refine ⟨P,⟨a⟩,width,hard,a.exact_erasure large ∅ (by simp) deg ?_,
    (bounds 0 le_rfl zero_lt_one).2⟩
  exact fun x _ b h => sub_eq_zero.mp (abs_nonpos_iff.mp (err x b h))

#check Access.exact_restriction
#print axioms Access.exact_restriction
#check Access.exact_failures
#print axioms Access.exact_failures
#check Access.exact_erasure
#print axioms Access.exact_erasure
#check linear_exact_degree
#print axioms linear_exact_degree
end
end PartialComposition.Secret.Linear
