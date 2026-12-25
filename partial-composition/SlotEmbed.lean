module
public import HalfWidth
public import CubeFailures

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Unbounded
open scoped Classical
noncomputable section

/-- Rails packed into `m` rows embed in every fixing outside a common guard.
    Each output coordinate is constant or copies a single input bit. -/
theorem embed {N : ℕ} {P : Printed N} (a : Access N (plan N) P)
    (large : 16 ≤ depth N) (m : ℕ) :
    ∃ S : Finset (Fin N), S.card ≤ N / (2 * groups N) + m * alphabet 4 * groups N ^ (plan N).length ∧
      ∀ {I : Type} {f : Promise (Cube I)} (r : Rails (valid large) (plan N) f),
      (∀ i, InRows N m (plan N) (r.wire i)) →
      ∀ y : Cube (Fin N), ∃ put : Cube I → Cube (Fin N),
        (∀ i, Deg (ordinary I).coord 1 (fun x => (ordinary _).coord i (put x))) ∧
        (∀ x b, f x = some b → P.family.promise (put x) = some b) ∧
        ∀ x i, i ∉ S → put x i = y i := by
  let v := valid large
  obtain ⟨_,_,head,_,chain,total,_⟩ := plan_spec large
  obtain ⟨S,size,cover,capture⟩ := row_guard large v m head chain total
  refine ⟨S,size,?_⟩
  intro I f r packed y
  let put (x : Cube I) (i : Fin N) :=
    if i ∈ S then decide (∃ j, r.wire j = i.val ∧ x j = true) else y i
  have onS (i : Fin N) (hi : i ∈ S) (x : Cube I) :
      put x i = true ↔ ∃ j, r.wire j = i.val ∧ x j = true := by simp [put,hi]
  refine ⟨put,?_,?_,fun _ _ h => ite_eq_right h⟩
  · intro i
    change Deg (ordinary I).coord 1 (fun x => sgn (put x i))
    by_cases hi : i ∈ S
    · by_cases h : ∃ j, r.wire j = i.val
      · obtain ⟨j,hj⟩ := h
        have e (x : Cube I) : put x i = x j := by
          apply Bool.eq_iff_iff.mpr
          rw [onS i hi]
          exact ⟨fun ⟨k,hk,hx⟩ => r.inj (hk.trans hj.symm) ▸ hx, fun hx => ⟨j,hj,hx⟩⟩
        simp_rw [e]
        exact Deg.var j
      · have e (x : Cube I) : put x i = false := Bool.eq_false_iff.mpr fun hx => by
          obtain ⟨j,hj,_⟩ := (onS i hi x).mp hx
          exact h ⟨j,hj⟩
        simp_rw [e]
        exact Deg.constant _
    · simp only [put,ite_eq_right hi]; exact Deg.constant _
  · intro x b hx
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

#check embed
#print axioms embed
end
end PartialComposition.Secret.Linear.Slot
