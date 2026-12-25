module

public import SlackExampleRows

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackExample
open Classical Finset FullPair Joint.TwoList Rectangular

variable {J F : Type} [Field F] {t k q e : ℕ}

private def target (j : J) (p : Primary t k) : Cell J t k :=
  point (mark j p) (plain (px p.1)) (plain (py p.2.1)) (some p.2.2)

private def test (j : J) (p : Primary t k) (a : Fin k) : Cell J t k :=
  point (mark j p) (aux a) (aux a) (some p.2.2)

private theorem plain_zero (j : J) (p : Primary t k) (a : Plain t) :
    gen p (.inl a) (target j p) = (0 : F) := by
  rcases a with u | v | u | v <;>
    simp [gen,unitAt,chooseY,target,d,point,snd,fst,plain,px,py] <;>
    exact Ne.symm

private theorem annihilate (j : J) (p : Primary t k) (i : Slot t k) (u : Cell J t k → F)
    (hu : Dep (cut p i).rest u) :
    gen p i (target j p) * u (target j p) +
      ∑ a, gen p i (test j p a) * u (test j p a) = 0 := by
  rcases i with v | ⟨a,b⟩ | i | b | v
  · rw [plain_zero]
    simp [gen,unitAt,test,d,point,fst,snd,plain,aux]
  · have eq (r : Fin k) : u (test j p r) = u (target j p) := by
      apply hu
      rintro ⟨_ | _,_ | _⟩ h
      · rfl
      · exact ((rest_iff _ _).mp h (by simp only [cut]; decide)).elim
      · exact ((rest_iff _ _).mp h (by simp only [cut]; decide)).elim
      · rfl
    rw [sum_eq_single a]
    · rw [eq]
      by_cases ab : a = b <;>
        simp [gen,link,test,target,d,point,fst,snd,plain,aux,ab]
    · intro r _ ne
      simp [gen,link,test,d,point,fst,snd,plain,aux,ne]
    · simp
  · simp [gen,modified,test,target,point,last]
  · simp [gen,test,target,point,last,d]
  · simp [gen,test,target,point,fst,snd,d,plain,aux,core]

/-- A single evaluation plus the auxiliary diagonal trace annihilates the
whole system, including every possible choice of free multipliers. -/
theorem obstruction (F : Type) [Field F] (M : Markers t k) (j : J) (p : Primary t k) :
    data F M j ∉ generated J F p := by
  rintro ⟨u,hu,eq⟩
  have zero : data F M j (target j p) + ∑ a, data F M j (test j p a) = 0 := by
    simp only [eq,eval]
    conv_lhs => rhs; rw [sum_comm]
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => annihilate j p i _ (hu i)
  rcases p with ⟨a,b,i,r⟩
  simp [data,target,test,mark,point,fst,snd,last,row,dot,d,plain,aux] at zero

def erased (F : Type) [Field F] (M : Markers t k) (j : J) (p : Primary t k) (x : Cell J t k) :=
  if (x out : Index J t k) = mark j p then 0 else data F M j x

theorem erase_mem (F : Type) [Field F] (M : Markers t k) (j : J) (p : Primary t k) :
    erased F M j p ∈ generated J F p := by
  let r (o : Index J t k) : Cell J t k → F :=
    if o = mark j p then 0 else if o.1 = j then row M o.2 else 0
  have eq : erased F M j p = (fun x => r (x out) x) := by
    funext x
    simp only [r,erased,data,ite_apply,Pi.zero_apply]
  rw [eq]
  apply assemble (fun i => (legal p i).2)
  rintro ⟨a,l⟩
  unfold r
  split
  · exact Submodule.zero_mem _
  · rename_i ne
    split
    · rename_i h
      exact other_rows M p l (fun e => ne (Prod.ext h e))
    · exact Submodule.zero_mem _

variable [Fintype J]

theorem retain_mark (M : Markers t k) (j : J) (p : Primary t k) (hq : 5*t+k+k*k+1 < q)
    (he : k*k+1 ≤ e) (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) :
    mark j p ∈ S out := by
  by_contra miss
  have ext : Extends S (data F M j) (patterns (cut p)) :=
    (keep j).2 _ (by rwa [slot_card]) (by rw [slot_card,data_rank]; omega) _
      (fun i => (legal p _).1)
  apply obstruction F M j p
  refine force ext (fixed p) ?_ (erase_mem F M j p) ?_
  · intro i x a ha
    have ne : a ≠ out := fun h => (legal p i).2 (h ▸ ha)
    have tr : a = last ∨ a = fst ∨ a = snd := by
      rcases a with ⟨_ | _,_ | _⟩ <;> first | decide | exact (ne rfl).elim
    rcases tr with rfl | xy
    · exact retain_z M j (by omega) S keep _
    · exact retain_xy F M j (by omega) S (keep j).1 a xy _
  · intro x hx
    exact (ite_eq_right (show x out ≠ mark j p from fun h => miss (h ▸ hx out))).symm

#check obstruction
#print axioms obstruction
#check retain_mark
#print axioms retain_mark
end SliceCore.Block.SlackExample
