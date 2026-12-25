module

public import JointKeys

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m t : ℕ} {V K : Type} [Fintype V] [Field K]
  {I D : Finset (Fin m)}

/-- In a local column, the key remembers exactly the free low letters. -/
theorem column_eval (b : V) (g u : Table (Fin m) V K)
    (hg : On (univ \ D) g) (hu : On D u) (x : Row I V) (z : Col I V) :
    (∑ r, column I D b g x r * u (combine I r z)) =
      if Local I D then g (combine I x z) * u (combine I x z) else 0 := by
  by_cases loc : Local I D
  · have fixed : g (combine I x (fun _ => b)) = g (combine I x z) := by
      apply hg
      intro a ha
      have low : a ∈ I := by
        by_contra h
        exact (mem_sdiff.mp ha).2 (loc a h)
      simp [combine, stitch, low]
    have free : u (combine I (key I D b x) z) = u (combine I x z) := by
      apply hu
      intro a ha
      by_cases h : a ∈ I <;> simp [combine, stitch, key, h, ha]
    rw [ite_eq_left loc, sum_eq_single (key I D b x)]
    · rw [column, ite_eq_left ⟨loc,rfl⟩, fixed, free]
    · intro r _ hr
      simp [column, Ne.symm hr]
    · simp
  · simp [column, loc]

variable (G : System (univ : Finset (Fin m)) V K t)

def locals (I : Finset (Fin m)) (b : V) : Matrix (Row I V) (Fin t × Row I V) K :=
  Matrix.of fun x l => column I (G.D l.1) b (G.g l.1) x l.2

abbrev Remote (I : Finset (Fin m)) := {j : Fin t // ¬Local I (G.D j)}

omit [Fintype V] in
/-- Transport the generic system's classical set difference to finite axes. -/
theorem fixed_on (j : Fin t) : On (univ \ G.D j) (G.g j) := by
  intro x y h
  apply G.depends j
  intro a ha
  apply h
  simpa only [mem_sdiff] using ha

/-- Use one common bank of columns for all high settings, and keep exactly
one crossing term per remaining generator. -/
theorem split_eval (b : V) (u : Fin t → Table (Fin m) V K)
    (hu : ∀ j, On (G.D j) (u j)) (x : Row I V) (z : Col I V) :
    (∑ l, locals G I b x l * u l.1 (combine I l.2 z)) +
      (∑ j : Remote G I, G.g j (combine I x z) * u j (combine I x z)) =
      (∑ j, G.g j * u j) (combine I x z) := by
  let s := fun j => Local I (G.D j)
  let v := fun j => G.g j (combine I x z) * u j (combine I x z)
  rw [Fintype.sum_prod_type, Finset.sum_apply]
  refine Eq.trans ?_ (Fintype.sum_subtype_add_sum_subtype s v)
  refine congrArg (· + _) ?_
  trans ∑ j, if s j then v j else 0
  · exact sum_congr rfl fun j _ => column_eval b _ _ (fixed_on G j) (hu j) x z
  rw [← sum_filter, sum_subtype _ (fun i => by simp : ∀ i, i ∈ univ.filter s ↔ s i)]

#check column_eval
#print axioms column_eval
#check split_eval
#print axioms split_eval
end SliceCore.Block.Joint
