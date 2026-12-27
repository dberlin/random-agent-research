module

public import RankSequential

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart

variable {k : ℕ} {F X : Type*} [Field F] [Fintype X]

def fill (s : Finset (Fin k)) (x : Axis k → X) (w : s → X) : Axis k → X
  | none => x none
  | some i => if h : i ∈ s then w ⟨i,h⟩ else x (some i)

def part (s : Finset (Fin k)) (T : Tensor k X F) (z : Fin k → X → F) (x : Axis k → X) :=
  ∑ w : s → X, T (fill s x w) * ∏ i : s, z i (w i)

variable {s : Finset (Fin k)} {i : Fin k}

def split (hi : i ∉ s) (X : Type*) : (↥(insert i s) → X) ≃ X × (s → X) where
  toFun w := (w ⟨i,mem_insert_self _ _⟩,fun j => w ⟨j,mem_insert_of_mem j.property⟩)
  invFun p j := if h : j.val ∈ s then p.2 ⟨j,h⟩ else p.1
  left_inv w := by
    ext j
    dsimp only
    split
    · rfl
    · rename_i h
      exact congrArg w (Subtype.ext ((mem_insert.mp j.property).resolve_right h).symm)
  right_inv p := by
    apply Prod.ext
    · simp [hi]
    · funext j; simp [j.property]

omit [Field F] [Fintype X] in
theorem split_fill (hi : i ∉ s) (x : Axis k → X) (b : X) (w : s → X) :
    fill (insert i s) x ((split hi X).symm (b,w)) = fill s (Function.update x (some i) b) w := by
  funext j
  cases j with
  | none => simp [fill]
  | some j =>
    by_cases e : j = i
    · subst j; simp [fill,split,hi]
    · by_cases h : j ∈ s <;> simp [fill,split,e,h]

omit [Fintype X] in
theorem split_prod (hi : i ∉ s) (z : Fin k → X → F) (b : X) (w : s → X) :
    (∏ j : ↥(insert i s), z j ((split hi X).symm (b,w) j)) = z i b * ∏ j : s, z j (w j) := by
  let g (j : Fin k) := if h : j ∈ s then w ⟨j,h⟩ else b
  change (∏ j : ↥(insert i s), z j (g j)) = _
  refine (Finset.prod_attach (insert i s) (fun j => z j (g j))).trans ?_
  rw [prod_insert hi,← Finset.prod_attach s (fun j => z j (g j))]
  congr 1
  · simp [g,hi]
  · exact prod_congr rfl fun j _ => by simp [g,j.property]

theorem insert_part (hi : i ∉ s) (T : Tensor k X F) (z : Fin k → X → F) :
    part (insert i s) T z = slice i (part s T z) (z i) := by
  funext x
  unfold part slice
  rw [← Equiv.sum_comp (split hi X).symm,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [sum_mul]
  exact sum_congr rfl fun w _ => by rw [split_fill,split_prod]; ring

theorem part_congr {z v : Fin k → X → F} (h : ∀ i ∈ s, z i = v i) (T : Tensor k X F) :
    part s T z = part s T v := by
  funext x
  apply sum_congr rfl
  intro w _; congr 1
  exact prod_congr rfl fun j _ => congrFun (h j j.property) _

theorem part_empty (T : Tensor k X F) (z : Fin k → X → F) : part ∅ T z = T := by
  funext x
  have eq (w : ↥(∅ : Finset (Fin k)) → X) : fill ∅ x w = x := by
    funext j; cases j <;> simp [fill]
  simp [part,eq]

theorem part_full (T : Tensor k X F) (z : Fin k → X → F) (x : Axis k → X) :
    part univ T z x = Weight.value (fun a w => T (insertSelector w a)) z (x none) := by
  let e : ↥(univ : Finset (Fin k)) ≃ Fin k :=
    ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩
  let f := e.arrowCongr (Equiv.refl X)
  unfold part Weight.value
  rw [← Equiv.sum_comp f]
  apply sum_congr rfl
  intro w _
  have h : fill univ x w = insertSelector (f w) (x none) := by
    funext j; cases j <;> simp [fill,insertSelector,f,e]
  rw [h]
  congr 1
  exact (Equiv.prod_comp e (fun j => z j (f w j)))

end PartitionRank.Release
end
