module
public import ThreeTrace

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {L : List (Gate I)}

private def restore (i : I) (bit : Bool) (u : Point {j // j ≠ i}) : Point I :=
  fun j => if h : j = i then bit else u ⟨j, h⟩

private def project (i : I) (u : Point I) : Point {j // j ≠ i} :=
  fun j => u j.val

private theorem pin_signed {f g : Wire I} (h : Avail L g) (s : Signed f g) : Avail L f := by
  rcases h with ⟨c,hc⟩ | ⟨j,hj⟩ | ⟨k,hk,sk⟩
  · obtain ⟨b,hb⟩ := s
    exact .inl ⟨c ^^ b, fun u => by rw [hb, hc]⟩
  · exact .inr (.inl ⟨j, s.trans hj⟩)
  · exact .inr (.inr ⟨k,hk,s.trans sk⟩)

-- A gate with a fixed parent reduces to a free unary operation.
private theorem pin_unary {f g : Wire I} (h : Avail L g) (op : Bool → Bool)
    (e : ∀ u, f u = op (g u)) : Avail L f := by
  by_cases same : op false = op true
  · refine .inl ⟨op true, fun u => ?_⟩
    rw [e]
    cases g u
    · exact same
    · rfl
  apply pin_signed h
  refine ⟨op false, fun u => ?_⟩
  rw [e]
  cases g u <;> cases hf : op false <;> cases ht : op true <;> simp [hf, ht] at same ⊢

variable {i : I} {bit : Bool} {u v : Point I} {M : List (Gate {j // j ≠ i})}

-- Until a gate has been saved, the only available wires distinguishing u
-- from v are the two signs of the pinned primary.
private theorem pin_wire (same : ∀ k, k ≠ i → u k = v k)
    (sim : ∀ g ∈ L, Avail M (g.val ∘ restore i bit) ∧ (M.length = L.length → g.val u = g.val v))
    {f : Wire I} (hf : Avail L f) :
    Avail M (f ∘ restore i bit) ∧ (M.length = L.length → f u ≠ f v → Signed f (input i)) := by
  rcases hf with ⟨c,hc⟩ | ⟨j,b,hj⟩ | ⟨g,hg,b,hs⟩
  · exact ⟨.inl ⟨c, fun w => hc _⟩, fun _ ne => (ne ((hc u).trans (hc v).symm)).elim⟩
  · by_cases e : j = i
    · subst j
      exact ⟨.inl ⟨bit ^^ b, fun w => by simp [hj, input, restore]⟩, fun _ _ => ⟨b,hj⟩⟩
    · refine ⟨.inr (.inl ⟨⟨j,e⟩, b, fun w => by simp [hj, input, restore, e]⟩), ?_⟩
      intro _ ne
      exact (ne (by rw [hj, hj]; exact Bool.xor_left_inj.mpr (same j e))).elim
  · obtain ⟨a,h⟩ := sim g hg
    refine ⟨pin_signed a ⟨b, fun w => hs _⟩, ?_⟩
    intro len ne
    exact (ne (by rw [hs, hs, h len])).elim

private theorem pin_program (i : I) (bit : Bool) (same : ∀ k, k ≠ i → u k = v k)
    (pr : Program L) :
    ∃ M : List (Gate {j // j ≠ i}), Program M ∧ M.length ≤ L.length ∧
      ∀ g ∈ L, Avail M (g.val ∘ restore i bit) ∧ (M.length = L.length → g.val u = g.val v) := by
  induction pr with
  | nil => exact ⟨[], .nil, le_rfl, by simp⟩
  | @cons L g _ hl hr ih =>
    obtain ⟨M,prog,size,sim⟩ := ih
    obtain ⟨al,dl⟩ := pin_wire same sim hl
    obtain ⟨ar,dr⟩ := pin_wire same sim hr
    by_cases free : Avail M (g.val ∘ restore i bit)
    · refine ⟨M, prog, Nat.le.step size, ?_⟩
      intro k hk
      refine ⟨?_, fun h => by simp only [List.length_cons] at h; omega⟩
      rcases List.mem_cons.mp hk with rfl | mem
      · exact free
      · exact (sim k mem).1
    let t : Gate {j // j ≠ i} := ⟨g.left ∘ restore i bit, g.right ∘ restore i bit, g.op⟩
    refine ⟨t :: M, .cons prog al ar, Nat.succ_le_succ size, ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl | mem
    · refine ⟨.inr (.inr ⟨t, List.mem_cons_self, Signed.refl _⟩), ?_⟩
      intro len
      have eq : M.length = L.length := Nat.succ.inj len
      have left : k.left u = k.left v := by
        by_contra ne
        obtain ⟨b,hb⟩ := dl eq ne
        apply free
        exact pin_unary ar (k.op (bit ^^ b)) (fun w => by simp [Gate.val, hb, input, restore])
      have right : k.right u = k.right v := by
        by_contra ne
        obtain ⟨b,hb⟩ := dr eq ne
        apply free
        exact pin_unary al (fun a => k.op a (bit ^^ b)) (fun w => by
          simp [Gate.val, hb, input, restore])
      exact congrArg₂ k.op left right
    · obtain ⟨a,d⟩ := sim k mem
      refine ⟨?_, fun len => d (Nat.succ.inj len)⟩
      rcases a with c | p | ⟨q,hq,sq⟩
      · exact .inl c
      · exact .inr (.inl p)
      · exact .inr (.inr ⟨q, List.mem_cons_of_mem _ hq, sq⟩)

/-- A constant column can be deleted at a saving of at least one gate,
with all truth columns on the three accepting points preserved. -/
theorem pin_common [Fintype I] {x y z : Point I} {L : List (Gate I)}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pr : Program L) (out : Avail L (triple x y z)) (notFull : ¬ Full x y z) :
    ∃ (J : Type) (_ : Fintype J) (a b c : Point J) (M : List (Gate J)),
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Program M ∧ Avail M (triple a b c) ∧ M.length < L.length ∧
      Fintype.card J + 1 = Fintype.card I ∧ spanSize a b c = spanSize x y z ∧
      (Rich L x y z → Rich M a b c) := by
  obtain ⟨i,hi⟩ := not_forall.mp notFull
  obtain ⟨e,d⟩ := not_not.mp hi
  obtain ⟨u,v,same,diff⟩ := triple_essential x y z xy xz yz i
  obtain ⟨M,prog,size,sim⟩ := pin_program i (x i) same pr
  obtain ⟨output,force⟩ := pin_wire same sim out
  have back (w : Point I) (hw : x i = w i) : restore i (x i) (project i w) = w := by
    funext j
    by_cases h : j = i <;> simp [restore, project, h, hw]
  have bx := back x rfl
  have by' := back y e
  have bz := back z (e.trans d)
  refine ⟨{j // j ≠ i}, inferInstance, project i x, project i y, project i z, M,
    fun eq => xy (bx.symm.trans ((congrArg (restore i (x i)) eq).trans by')),
    fun eq => xz (bx.symm.trans ((congrArg (restore i (x i)) eq).trans bz)),
    fun eq => yz (by'.symm.trans ((congrArg (restore i (x i)) eq).trans bz)),
    prog, ?_, ?_, ?_, ?_, ?_⟩
  · have test (w : Point {j // j ≠ i}) (p : Point I) (h : restore i (x i) (project i p) = p) :
        restore i (x i) w = p ↔ w = project i p := by
      refine ⟨fun he => ?_, fun he => he ▸ h⟩
      rw [← he]
      funext j
      simp [project, restore, j.property]
    have eq : triple x y z ∘ restore i (x i) = triple (project i x) (project i y) (project i z) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, triple, decide_eq_true_iff, test w x bx, test w y by',
        test w z bz]
    exact eq ▸ output
  · exact lt_of_le_of_ne size fun h => triple_not_avail_nil x y z xy xz yz
      (.inr (.inl ⟨i, force h diff⟩))
  · rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
    have pos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨i⟩)
    omega
  · unfold spanSize
    refine card_bij (fun j _ => j.val) (fun j hj => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hj).2⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro j hj
    have ne : j ≠ i := by
      rintro rfl
      exact (mem_filter.mp hj).2 ⟨e,d⟩
    exact ⟨⟨j,ne⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩, rfl⟩
  · intro rich
    apply rich_transfer rich
    intro f hf
    exact ⟨f ∘ restore i (x i), (pin_wire same sim hf).1,
      congrArg f bx, congrArg f by', congrArg f bz⟩

#check pin_common
#print axioms pin_common
end
end ThreePoint
