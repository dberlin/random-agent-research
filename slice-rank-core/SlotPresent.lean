module

public import TensorSlot

@[expose] public section
noncomputable section
namespace SliceCore.Block.TensorBasis
open Classical Module
variable {m n p t : ℕ} {F : Type} [Field F]

private theorem term_of_mem (a : Slot m n p F) {D} (h : D ∈ a.space) : D ∈ a.terms := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero =>
    cases a <;> refine ⟨0, ?_⟩ <;> simp [funext_iff]
  | add _ _ _ _ hx hy =>
    cases a <;> obtain ⟨u, rfl⟩ := hx <;> obtain ⟨v, rfl⟩ := hy <;>
      refine ⟨u + v, ?_⟩ <;> simp [funext_iff, mul_add, add_smul]
  | smul r _ _ hx =>
    cases a <;> obtain ⟨u, rfl⟩ := hx <;> refine ⟨r • u, ?_⟩ <;>
      simp [funext_iff, mul_left_comm, smul_smul]

private theorem split_axis {X : Submodule F (Fin m → F)} {v f : Fin m → F}
    (h : f ∈ X ⊔ Submodule.span F {v}) : ∃ r : F, (fun i => f i - v i * r) ∈ X := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨r, by simpa [mul_comm r] using ha⟩

private theorem axis_budget (X : Submodule F (Fin m → F)) (v : Fin m → F) :
    finrank F ↥(X ⊔ Submodule.span F {v}) ≤ finrank F X + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq X (Submodule.span F {v})
  have h' := finrank_span_le_card (R := F) ({v} : Set (Fin m → F))
  simp at h'
  omega

private theorem extend_slot {S U : Submodule F (Grid m n p → F)}
    (D : Presentation S U t) (a : Slot m n p F) :
    Nonempty (Presentation (S ⊔ a.space) (U ⊔ a.space) (t+1)) := by
  have left := fun T h => Submodule.mem_sup_left (T := a.space) (D.left T h)
  have mid := fun T h => Submodule.mem_sup_left (T := a.space) (D.middle T h)
  have last := fun T h => Submodule.mem_sup_left (T := a.space) (D.last T h)
  have xy := fun l u => Submodule.mem_sup_left (T := a.space) (D.xy l u)
  have xz := fun l u => Submodule.mem_sup_left (T := a.space) (D.xz l u)
  have yz := fun l u => Submodule.mem_sup_left (T := a.space) (D.yz l u)
  have addTerm {T H} (hT : T ∈ S) (hH : H ∈ a.terms) : T + H ∈ S ⊔ a.space :=
    Submodule.add_mem_sup hT (Submodule.subset_span hH)
  have split (T) (hT : T ∈ U ⊔ a.space) : ∃ B ∈ U, ∃ H ∈ a.terms, T = B + H := by
    obtain ⟨B, hB, H, hH, rfl⟩ := Submodule.mem_sup.mp hT
    exact ⟨B, hB, H, term_of_mem a hH, rfl⟩
  have hb := D.budget
  cases a with
  | x f =>
    refine ⟨⟨D.X ⊔ Submodule.span F {f}, D.Y, D.Z, _, _, _, _, D.P, D.Q, D.R, D.G,
      by have := axis_budget D.X f; omega, ?_, mid, last, xy, xz, yz, ?_⟩⟩
    · intro T h
      choose r hr using fun j k => split_axis (h j k)
      let H : Grid m n p → F := fun i => f i.1 * r i.2.1 i.2.2
      exact sub_add_cancel T H ▸ addTerm (D.left (T-H) hr) ⟨r, rfl⟩
    · intro T h
      obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
      obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
      refine ⟨A + (fun i => f i.1 * c i.2.1 i.2.2), B,C,u,v,w,r,?_,hB,hC, by ac_rfl⟩
      intro j k
      exact Submodule.add_mem_sup (hA j k) (Submodule.mem_span_singleton.mpr
        ⟨c j k, funext fun i => mul_comm _ _⟩)
  | y f =>
    refine ⟨⟨D.X, D.Y ⊔ Submodule.span F {f}, D.Z, _, _, _, _, D.P, D.Q, D.R, D.G,
      by have := axis_budget D.Y f; omega, left, ?_, last, xy, xz, yz, ?_⟩⟩
    · intro T h
      choose r hr using fun i k => split_axis (h i k)
      let H : Grid m n p → F := fun i => f i.2.1 * r i.1 i.2.2
      exact sub_add_cancel T H ▸ addTerm (D.middle (T-H) hr) ⟨r, rfl⟩
    · intro T h
      obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
      obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
      refine ⟨A, B + (fun i => f i.2.1 * c i.1 i.2.2), C,u,v,w,r,hA,?_,hC, by ac_rfl⟩
      intro i k
      exact Submodule.add_mem_sup (hB i k) (Submodule.mem_span_singleton.mpr
        ⟨c i k, funext fun j => mul_comm _ _⟩)
  | z f =>
    refine ⟨⟨D.X, D.Y, D.Z ⊔ Submodule.span F {f}, _, _, _, _, D.P, D.Q, D.R, D.G,
      by have := axis_budget D.Z f; omega, left, mid, ?_, xy, xz, yz, ?_⟩⟩
    · intro T h
      choose r hr using fun i j => split_axis (h i j)
      let H : Grid m n p → F := fun i => f i.2.2 * r i.1 i.2.1
      exact sub_add_cancel T H ▸ addTerm (D.last (T-H) hr) ⟨r, rfl⟩
    · intro T h
      obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
      obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
      refine ⟨A,B,C + (fun i => f i.2.2 * c i.1 i.2.1),u,v,w,r,hA,hB,?_, by ac_rfl⟩
      intro i j
      exact Submodule.add_mem_sup (hC i j) (Submodule.mem_span_singleton.mpr
        ⟨c i j, funext fun k => mul_comm _ _⟩)
  | xy f =>
    refine ⟨⟨D.X,D.Y,D.Z,D.d+1,_,_,_,Fin.cons f D.P,D.Q,D.R,D.G,
      by omega, left, mid, last, ?_, xz, yz, ?_⟩⟩
    · intro l u
      cases l using Fin.cases with
      | zero => exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, rfl⟩)
      | succ i => exact xy i u
    · intro T h
      obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
      obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
      refine ⟨A,B,C,Fin.cons c u,v,w,r,hA,hB,hC,?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ac_rfl
  | xz f =>
    refine ⟨⟨D.X,D.Y,D.Z,_,D.h₁+1,_,_,D.P,Fin.cons f D.Q,D.R,D.G,
      by omega, left, mid, last, xy, ?_, yz, ?_⟩⟩
    · intro l u
      cases l using Fin.cases with
      | zero => exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, rfl⟩)
      | succ i => exact xz i u
    · intro T h
      obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
      obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
      refine ⟨A,B,C,u,Fin.cons c v,w,r,hA,hB,hC,?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ac_rfl
  | yz f =>
    refine ⟨⟨D.X,D.Y,D.Z,_,_,D.h₂+1,_,D.P,D.Q,Fin.cons f D.R,D.G,
      by omega, left, mid, last, xy, xz, ?_, ?_⟩⟩
    · intro l u
      cases l using Fin.cases with
      | zero => exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, rfl⟩)
      | succ i => exact yz i u
    · intro T h
      obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
      obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
      refine ⟨A,B,C,u,v,Fin.cons c w,r,hA,hB,hC,?_⟩
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ac_rfl
  | full f =>
    refine ⟨⟨D.X,D.Y,D.Z,_,_,_,D.g+1,D.P,D.Q,D.R,Fin.cons f D.G,
      by omega, left, mid, last, xy, xz, yz, ?_⟩⟩
    intro T h
    obtain ⟨L, hL, H, ⟨c, rfl⟩, rfl⟩ := split T h
    obtain ⟨A,B,C,u,v,w,r,hA,hB,hC,rfl⟩ := D.cover L hL
    refine ⟨A,B,C,u,v,w,Fin.cons c r,hA,hB,hC,?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ac_rfl

theorem present_slots (s : Fin t → Slot m n p F) (T : Grid m n p → F) :
    Nonempty (Presentation (generated s) (generated s ⊔ Submodule.span F {T}) (t+1)) := by
  induction t with
  | zero =>
    simp only [generated, iSup_of_empty, bot_sup_eq]
    refine ⟨⟨⊥,⊥,⊥,0,0,0,1,Fin.elim0,Fin.elim0,Fin.elim0,fun _ => T,
      by simp, ?_, ?_, ?_, fun l => Fin.elim0 l, fun l => Fin.elim0 l,
      fun l => Fin.elim0 l, ?_⟩⟩
    · intro B h
      simp only [Submodule.mem_bot] at h ⊢
      exact funext fun ⟨i,j,k⟩ => congrFun (h j k) i
    · intro B h
      simp only [Submodule.mem_bot] at h ⊢
      exact funext fun ⟨i,j,k⟩ => congrFun (h i k) j
    · intro B h
      simp only [Submodule.mem_bot] at h ⊢
      exact funext fun ⟨i,j,k⟩ => congrFun (h i j) k
    · intro B h
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp h
      exact ⟨0,0,0,Fin.elim0,Fin.elim0,Fin.elim0,fun _ => r,fun _ _ => Submodule.zero_mem _,
        fun _ _ => Submodule.zero_mem _,fun _ _ => Submodule.zero_mem _, by simp⟩
  | succ t ih =>
    let tail := fun i : Fin t => s i.succ
    have eq : generated s = generated tail ⊔ (s 0).space := by
      apply le_antisymm
      · apply iSup_le
        intro i
        cases i using Fin.cases with
        | zero => exact le_sup_right
        | succ j => exact le_sup_of_le_left (le_iSup (fun i => (tail i).space) j)
      · exact sup_le (iSup_le fun i => le_iSup (fun j => (s j).space) i.succ)
          (le_iSup (fun j => (s j).space) 0)
    rw [eq, sup_right_comm]
    obtain ⟨D⟩ := ih tail
    exact extend_slot D (s 0)

#check present_slots
#print axioms present_slots
end SliceCore.Block.TensorBasis
