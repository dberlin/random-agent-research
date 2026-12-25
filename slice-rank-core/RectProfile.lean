module

public import SectionDecode
public import SlackProtectProfile

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular
open Classical Finset Slack
variable {I J F E : Type} [Field F] [Field E] [Fintype I] {X : I → Type} {s : I} {l : ℕ}

def padSystem (G : RowSystem X E s l) : System (univ.erase s) (∀ i, X i) E l where
  D j := (G.block j).erase s
  sub _ := erase_subset_erase s (subset_univ _)
  g j := Rect.pad (G.gen j)
  depends j _ _ h := G.dep j _ _ fun i hi => congrFun (h i (mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨fun e => hi (e.symm ▸ G.contains j),mem_univ _⟩,
      fun he => hi (mem_erase.mp he).2⟩)) i

section
variable [∀ i, Nonempty (X i)]

/-- Even arbitrary padded multipliers restrict to valid multipliers on the original blocks. -/
theorem pad_row_mem (G : RowSystem X E s l) (H : (∀ i, X i) → E) :
    Rect.pad H ∈ (padSystem G).space ↔ H ∈ G.space := by
  constructor
  · rintro ⟨u,dep,eq⟩
    refine ⟨fun j x => u j (fun i => Rect.embed i (x i)),
      fun j _ _ e => dep j _ _ fun i hi => congrArg (Rect.embed i) (e i hi), ?_⟩
    funext x
    simpa only [padSystem, Rect.pad, Rect.embed, Function.update_self, Finset.sum_apply,
      Pi.mul_apply] using congrFun eq (fun i => Rect.embed i (x i))
  · rintro ⟨u,dep,eq⟩
    refine ⟨fun j => Rect.pad (u j), fun j _ _ e => dep j _ _ fun i hi => congrFun (e i hi) i, ?_⟩
    funext x
    simpa only [padSystem, Rect.pad, Finset.sum_apply, Pi.mul_apply] using
      congrFun eq (fun i => x i i)

-- Projection alone would copy an exceptional row to every letter above it.
private def sparse (s : I) (T : (∀ i, X i) → F) : Table I (∀ i, X i) F :=
  fun x => if Rect.embed s (x s s) = x s then Rect.pad T x else 0

variable [Fintype J]

private theorem sparse_row (T : J → (∀ i, X i) → F) (s : I) (g : F →+* E) (c : J → E)
    (w : ∀ i, X i) :
    rows s (fun x => ∑ j, c j * g (sparse s (T j) x)) w =
      if Rect.embed s (w s) = w then
        Rect.pad (fun x => ∑ j, c j * g (T j (Function.update x s (w s)))) else 0 := by
  funext x
  have eq : (fun i => Function.update x s w i i) = Function.update (fun i => x i i) s (w s) := by
    funext i
    by_cases hi : i = s
    · subst i; simp
    · simp only [Function.update_of_ne hi]
  change (∑ j, c j * g (sparse s (T j) (Function.update x s w))) = _
  by_cases hw : Rect.embed s (w s) = w <;> simp [sparse, Rect.pad, hw, eq]
end

variable [Fintype J] [∀ i, Fintype (X i)]

/-- Lemma 9 for unequal finite alphabets. All witness data may vary by position. -/
theorem exceptional_count (T : J → (∀ i, X i) → F) (s : I) (A : Finset (X s))
    (q : ℕ) (hq : 0 < q)
    (bad : ∀ u ∈ A, ∃ (E : Type) (_ : Field E) (g : F →+* E) (c : J → E)
      (l : ℕ) (_ : l < q) (G : RowSystem X E s l),
      let R := fun v x => ∑ j, c j * g (T j (Function.update x s v))
      (∀ v, v ≠ u → R v ∈ G.space) ∧ R u ∉ G.space) :
    A.card ≤ Fintype.card J * Block.cost q (Fintype.card I - 1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  by_cases ne : Nonempty (∀ i, X i)
  · let : ∀ i, Nonempty (X i) := fun i => ⟨Classical.choice ne i⟩
    let e := Rect.embed (V := X) s
    have back (u : X s) : e u s = u := Function.update_self _ _ _
    have inj : Function.Injective e := (show Function.LeftInverse (fun w => w s) e from back).injective
    rw [← card_image_of_injective A inj]
    refine Block.exceptional_count (fun j => sparse s (T j)) s (A.image e) t ?_
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨E,inst,g,c,l,len,G,inside,out⟩ := bad u hu
    refine ⟨E,inst,g,c,l,Nat.le_of_lt_succ len,padSystem G,?_,?_⟩
    · intro w hw
      rw [sparse_row]
      split
      · rename_i he
        exact (pad_row_mem G _).mpr (inside _ (fun h => hw (he.symm.trans (congrArg e h))))
      · exact Submodule.zero_mem _
    · rw [sparse_row,back,ite_eq_left (show Rect.embed s u = e u from rfl),pad_row_mem]
      exact out
  · have hA : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨E,inst,g,c,l,len,G,_,out⟩ := bad u hu
      exact out ⟨fun _ => 0,fun _ _ _ _ => rfl,funext fun x => (ne ⟨x⟩).elim⟩
    simp [hA]

/-- The stronger profile statement of Theorem 10, without requiring the generators
    to arise from partitions. The ground space precedes every choice of extension. -/
theorem profile_envelope (T : J → (∀ i, X i) → F) (s : I) (q : ℕ) (hq : 0 < q) :
    ∃ W : Submodule F (X s → F), Module.finrank F W ≤
      Fintype.card J * Block.cost q (Fintype.card I - 1) ∧
    ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
      ∀ G : RowSystem X E s l, ∀ H : (∀ i, X i) → E,
      (∀ x v, H (Function.update x s v) = H x) → H ∉ G.space → ∀ f : X s → E,
      (∀ v, (fun x => ∑ j, c j * g (T j (Function.update x s v))) - f v • H ∈ G.space) →
        f ∈ extendSpace g W := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  by_cases ne : Nonempty (∀ i, X i)
  · let : ∀ i, Nonempty (X i) := fun i => ⟨Classical.choice ne i⟩
    obtain ⟨Y,size,cover⟩ := envelope (fun j => sparse s (T j)) s t
    let e := Rect.embed (V := X) s
    let L := LinearMap.funLeft F F e
    refine ⟨Y.map L,(Submodule.finrank_map_le _ _).trans size,?_⟩
    intro E _ g c l len G H dep out f mem
    have onH : On (univ.erase s) (Rect.pad H) := by
      intro x y h
      have eq : Function.update (fun i => x i i) s (y s s) = fun i => y i i := by
        funext i
        by_cases hi : i = s
        · subst i; simp
        · rw [Function.update_of_ne hi]
          exact congrFun (h i (mem_erase.mpr ⟨hi,mem_univ _⟩)) i
      exact (dep (fun i => x i i) (y s s)).symm.trans (congrArg H eq)
    let p (w : ∀ i, X i) := if e (w s) = w then f (w s) else 0
    have hp : p ∈ extendSpace g Y := by
      apply cover E g c (Nat.le_of_lt_succ len) (padSystem G) _ onH (mt (pad_row_mem G H).mp out)
      intro w
      rw [sparse_row]
      by_cases hw : e (w s) = w
      · rw [ite_eq_left hw,show p w = f (w s) from ite_eq_left hw]
        exact (pad_row_mem G _).mpr (mem (w s))
      · rw [ite_eq_right hw,show p w = 0 from ite_eq_right hw,zero_smul,sub_zero]
        exact Submodule.zero_mem _
    have pull (u : (∀ i, X i) → E) (hu : u ∈ extendSpace g Y) :
        (fun v => u (e v)) ∈ extendSpace g (Y.map L) := by
      induction hu using Submodule.span_induction with
      | mem y h =>
        obtain ⟨z,rfl⟩ := h
        exact Submodule.subset_span ⟨⟨L z.val,z.val,z.property,rfl⟩,rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul c x _ hx => exact Submodule.smul_mem _ c hx
    simpa only [p,e,Rect.embed,Function.update_self,ite_true] using pull p hp
  · refine ⟨⊥,by simp,?_⟩
    intro E _ g c l len G H dep out
    exact (out ⟨fun _ => 0,fun _ _ _ _ => rfl,funext fun x => (ne ⟨x⟩).elim⟩).elim

#check pad_row_mem
#print axioms pad_row_mem
#check exceptional_count
#print axioms exceptional_count
#check profile_envelope
#print axioms profile_envelope
end SliceCore.Block.Rectangular
