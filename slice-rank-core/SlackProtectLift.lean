module

public import SlackProtectMove

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical
variable {I E : Type} [Field E] {X : I → Type} {l : ℕ}
    {p : Fin l → Pattern I} {a : Fin l → Finset I → (∀ i, X i) → E}
    [Fintype I] (D : Box E X) (U : (∀ i, X i) → E)

/-- Release axes using the actual linear maps, not a new choice of sections. -/
private theorem release (dep : LocalFactors p a)
    (eq : ∀ x, (∀ i, x i ∈ D.letters i) → U x = ∑ j, ∏ B ∈ (p j).parts, a j B x)
    (A : Finset I) :
    ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
      (∀ x, (∀ i ∉ A, x i ∈ D.letters i) → D.project U x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
      (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ D.letters i) → u j B x = a j B x) ∧
      ∀ i ∈ A, ∀ j, {i} ∈ (p j).parts → ∀ x, u j {i} x = D.axis i (a j {i}) x := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨a,dep,?_,fun _ _ _ _ _ => rfl,by simp⟩
    intro x h
    have hx (i) := h i (by simp)
    exact (D.project_agree U x hx).trans (eq x hx)
  | @insert i A _ ih =>
    obtain ⟨u,hu,old,pins,one⟩ := ih
    let w (j : Fin l) (B : Finset I) := if i ∈ B then D.axis i (u j B) else u j B
    refine ⟨w,?_,?_,?_,?_⟩
    · intro j B h x y agree
      by_cases hi : i ∈ B
      · have fibre : (fun v => u j B (Function.update x i v)) =
            fun v => u j B (Function.update y i v) := by
          funext v
          apply hu j B h
          intro k hk
          by_cases e : k = i
          · subst k; simp
          simp only [Function.update_of_ne e,agree k hk]
        simp only [w,ite_eq_left hi,Box.axis,LinearMap.coe_mk,AddHom.coe_mk,agree i hi,fibre]
      · simp only [w,ite_eq_right hi,hu j B h x y agree]
    · intro x hx
      let term (j : Fin l) (x) := ∏ B ∈ (p j).parts, u j B x
      have replace : D.project U x = D.axis i (∑ j, term j) x := by
        rw [← congrFun (D.project_fix U i) x]
        apply congrFun ((D.decoder i).localize _ _ ?_) (x i)
        intro z hz
        simp only [Finset.sum_apply,term]
        apply old
        intro k hk
        by_cases e : k = i
        · subst k; simpa using hz
        rw [Function.update_of_ne e]
        exact hx k (by simp [e,hk])
      rw [replace,map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨B,⟨hb,hi⟩,uniq⟩ := (p j).unique i
      let r := ∏ C ∈ (p j).parts.erase B, w j C x
      have fibre : (fun z => term j (Function.update x i z)) =
          r • (fun z => u j B (Function.update x i z)) := by
        funext z
        simp only [term,Pi.smul_apply,smul_eq_mul]
        rw [← Finset.prod_erase_mul _ _ hb]
        apply congrArg (· * u j B (Function.update x i z))
        apply Finset.prod_congr rfl
        intro C hc
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hc
        have miss : i ∉ C := fun h => ne (uniq C ⟨mem,h⟩)
        rw [show w j C = u j C from ite_eq_right miss]
        exact hu j C mem _ _ fun k hk => Function.update_of_ne (by rintro rfl; contradiction) _ _
      rw [← Finset.prod_erase_mul _ _ hb,show w j B = _ from ite_eq_left hi]
      change (D.decoder i).lift (fun z => term j (Function.update x i z)) (x i) = r * _
      rw [fibre,map_smul]
      rfl
    · intro j B hb x hx
      by_cases hi : i ∈ B
      · simp only [w,ite_eq_left hi,Box.axis,LinearMap.coe_mk,AddHom.coe_mk,
          (D.decoder i).section_eq _ _ (hx i hi),Function.update_eq_self,pins j B hb x hx]
      · simp [w,hi,pins j B hb x hx]
    · intro k hk j hj x
      by_cases e : i = k
      · subst k
        simp only [w,Finset.mem_singleton,ite_true]
        apply congrFun ((D.decoder i).localize _ _ ?_) (x i)
        intro z hz
        apply pins j _ hj
        intro k hk; obtain rfl := Finset.mem_singleton.mp hk; simpa using hz
      · simpa only [w,Finset.mem_singleton,ite_eq_right e] using
          one k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm e)) j hj x

theorem decode_list (dep : LocalFactors p a)
    (eq : ∀ x, (∀ i, x i ∈ D.letters i) → U x = ∑ j, ∏ B ∈ (p j).parts, a j B x) :
    ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
      (∀ x, D.project U x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
      (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ D.letters i) → u j B x = a j B x) ∧
      ∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x = D.axis i (a j {i}) x := by
  obtain ⟨u,hu,rep,pins,one⟩ := release D U dep eq Finset.univ
  exact ⟨u,hu,fun x => rep x (by simp),pins,fun j i => one i (Finset.mem_univ _) j⟩

variable [Nonempty I] [∀ i, Fintype (X i)] {R : Set (Pattern I)}

/-- The decoded minimum is exactly the physical minimum, even with empty sides. -/
theorem decode_rank (hr : R.Nonempty) : rank hr (Rect.keep D.letters U) = rank hr (D.project U) := by
  apply le_antisymm
  · obtain ⟨p,ok,h⟩ := ranked hr (D.project U)
    have eq : Rect.keep D.letters (D.project U) = Rect.keep D.letters U := by
      funext x
      unfold Rect.keep
      split
      · exact D.project_agree U x ‹_›
      · rfl
    exact rank_le hr ⟨p,ok,eq ▸ h.masked D.letters⟩
  · obtain ⟨p,ok,a,dep,eq⟩ := ranked hr (Rect.keep D.letters U)
    obtain ⟨u,hu,rep,_⟩ := decode_list D U (p := p) (a := a) dep
      (fun x hx => by simpa only [Rect.keep,ite_eq_left hx] using eq x)
    exact rank_le hr ⟨p,ok,u,hu,rep⟩

variable {q e : ℕ}

theorem lift_list (h : Same q e U (D.project U) D.letters) (hr : R.Nonempty) (hl : l < q)
    (near : l ≤ rank hr U + e) (ok : ∀ j, p j ∈ R) (dep : LocalFactors p a)
    (eq : ∀ x, (∀ i, x i ∈ D.letters i) → U x = ∑ j, ∏ B ∈ (p j).parts, a j B x) :
    ∃ u : Fin l → Finset I → (∀ i, X i) → E, LocalFactors p u ∧
      (∀ x, U x = ∑ j, ∏ B ∈ (p j).parts, u j B x) ∧
      (∀ j B, B ∈ (p j).parts → ∀ x, (∀ i ∈ B, x i ∈ D.letters i) → u j B x = a j B x) ∧
      ∀ j i, {i} ∈ (p j).parts → ∀ x, u j {i} x = D.axis i (a j {i}) x := by
  cases isEmpty_or_nonempty (∀ i, X i) with
  | inl empty => exact ⟨a,dep,fun x => (empty.false x).elim,fun _ _ _ _ _ => rfl,
      fun _ _ _ x => (empty.false x).elim⟩
  | inr nonempty =>
    obtain ⟨x₀⟩ := nonempty
    obtain ⟨u,hu,rep,pins,one⟩ := decode_list D U dep eq
    let f (j) (i : I) (v : X i) := u j {i} (Function.update x₀ i v)
    have hf (j i) (hi : {i} ∈ (p j).parts) (x) : u j {i} x = f j i (x i) := by
      apply hu j _ hi
      intro k hk; obtain rfl := Finset.mem_singleton.mp hk; simp
    have := h.ranks hr
    obtain ⟨b,hb,total,keep,tr⟩ := h.2 R hr _ hl (by omega) p ok _ le_rfl f a
      ⟨u,hu,rep,hf,pins⟩
    exact ⟨b,hb,total,tr,fun j i hi x => (keep j i hi x).trans
      ((hf j i hi x).symm.trans (one j i hi x))⟩

#check decode_rank
#print axioms decode_rank
#check lift_list
#print axioms lift_list
end SliceCore.Block.Rectangular.Slack
