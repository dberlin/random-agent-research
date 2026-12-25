module

public import JointKeys

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t H : ℕ} {V K : Type} [Fintype V] [Field K] {I : Finset (Fin m)}
  {idx : Fin m → V → ℕ} {f : Table (Fin m) V K}

/-- A local column paired with arbitrary high weights is a single generator term,
with the weights extended by zero outside the high tuples. -/
theorem KillsProper.column_zero {G : System (univ : Finset (Fin m)) V K t} (kill : KillsProper G f)
    (outside : ∃ a, a ∉ I)
    (b : V) (j : Fin t) (r : Row I V) (d : High idx I H → K) :
    (∑ z, ∑ x, upperMatrix idx f I H x z * (column I (G.D j) b (G.g j) x r * d z)) = 0 := by
  by_cases loc : Local I (G.D j)
  · let e := Equiv.piEquivPiSubtypeProd (fun a => a ∈ I) (fun _ => V)
    let P : Col I V → Prop := fun z => ∀ a : {a // a ∉ I}, H < idx a (z a)
    let w (z : Col I V) := if h : P z then d ⟨z,h⟩ else 0
    let u : Table (Fin m) V K := fun y =>
      if key I (G.D j) b (e y).1 = r then w (e y).2 else 0
    have dep : On (G.D j) u := by
      intro y y' agree
      have hk : key I (G.D j) b (e y).1 = key I (G.D j) b (e y').1 := by
        funext a
        unfold key
        split
        · exact agree _ ‹_›
        · rfl
      have hz : (e y).2 = (e y').2 := funext fun a => agree a (loc a a.property)
      unfold u
      rw [hk,hz]
    have fixed (x : Row I V) (z : Col I V) :
        G.g j (e.symm (x,z)) = G.g j (combine I x (fun _ => b)) := by
      apply G.depends j
      intro a ha
      have h : a ∈ I := by
        let : DecidableEq (Fin m) := fun i k => propDecidable (i = k)
        exact by_contra fun hn => (mem_sdiff.mp ha).2 (loc a hn)
      simp [combine, stitch, e, h]
    obtain ⟨a, ha⟩ := outside
    have zero := kill j ⟨a,loc a ha⟩ u dep
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right] at zero
    let v (z : Col I V) := ∑ x : Row I V,
      f (e.symm (x,z)) * ((G.g j * u) (e.symm (x,z)))
    change ∑ z, v z = 0 at zero
    calc
      _ = ∑ z ∈ univ.filter P, v z := by
        rw [sum_subtype _ (show ∀ z, z ∈ univ.filter P ↔ P z by simp)]
        refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
        have hz : P z.val := z.property
        simp only [Pi.mul_apply, fixed, u, e.apply_symm_apply, w, dite_eq_left hz]
        by_cases k : key I (G.D j) b x = r <;> simp [column, loc, k, upperMatrix, stitch, e]
      _ = ∑ z, v z := by
        apply sum_subset (filter_subset _ _)
        intro z _ hz
        have hn : ¬ P z := fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)
        simp [v, u, w, hn]
      _ = 0 := zero
  · simp [column, loc]

#check KillsProper.column_zero
#print axioms KillsProper.column_zero
end SliceCore.Block.Joint
