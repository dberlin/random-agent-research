module

public import TwoListGuardBase

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset Rectangular

variable {I F J : Type} {X Y : I → Type} [Field F] {l : ℕ}

/-- The data are zero off their original alphabets. -/
def padded [∀ i, Nonempty (X i)] (e : ∀ i, X i ↪ Y i) (T : (∀ i, X i) → F)
    (y : ∀ i, Y i) : F :=
  if ∀ i, y i ∈ Set.range (e i) then T (fun i => Function.invFun (e i) (y i)) else 0

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]

def pre (e : ∀ i, X i ↪ Y i) (S : ∀ i, Finset (Y i)) (i : I) :=
  univ.filter fun x => e i x ∈ S i

omit [∀ i, Nonempty (X i)] in
private theorem mem_pre (e : ∀ i, X i ↪ Y i) (S : ∀ i, Finset (Y i)) (i : I) (x : X i) :
    x ∈ pre e S i ↔ e i x ∈ S i := by simp [pre]

/-- Pull the extension property back through zero padding. The input factors
are zero-extended on each of their own blocks before applying the hypothesis. -/
theorem Extends.unpad {S : ∀ i, Finset (Y i)} {p : Fin l → Pattern I}
    (e : ∀ i, X i ↪ Y i) {T : (∀ i, X i) → F} (h : Extends S (padded e T) p) :
    Extends (pre e S) T p := by
  intro a dep eq
  let r (y : ∀ i, Y i) (i : I) := Function.invFun (e i) (y i)
  let lift (j : Fin l) (B : Finset I) (y : ∀ i, Y i) :=
    if ∀ i ∈ B, y i ∈ Set.range (e i) then a j B (r y) else 0
  have localize : LocalFactors p lift := by
    intro j B hb y z same
    have iff : (∀ i ∈ B, y i ∈ Set.range (e i)) ↔ ∀ i ∈ B, z i ∈ Set.range (e i) :=
      forall_congr' fun i => forall_congr' fun hi => by rw [same i hi]
    have d := dep j B hb (r y) (r z) (fun i hi => congrArg (Function.invFun (e i)) (same i hi))
    simp only [lift,iff,d]
  have rep (y) (hy : ∀ i, y i ∈ S i) : padded e T y = ∑ j, ∏ B ∈ (p j).parts, lift j B y := by
    by_cases hit : ∀ i, y i ∈ Set.range (e i)
    · have inside (i : I) : r y i ∈ univ.filter fun x => e i x ∈ S i := by
        simp [r,Function.invFun_eq (hit i),hy]
      simp only [padded,lift,hit,implies_true,ite_true]
      exact eq (r y) inside
    · obtain ⟨i,hi⟩ := not_forall.mp hit
      rw [padded,ite_eq_right hit]
      symm
      refine sum_eq_zero fun j _ => ?_
      obtain ⟨B,⟨hb,mem⟩,_⟩ := (p j).unique i
      exact prod_eq_zero hb (ite_eq_right fun all => hi (all i mem))
  obtain ⟨u,du,full,pin⟩ := h lift localize rep
  let push (x : ∀ i, X i) (i : I) := e i (x i)
  have back (x) : r (push x) = x := funext fun i => Function.leftInverse_invFun (e i).injective _
  have image (x i) : push x i ∈ Set.range (e i) := ⟨_,rfl⟩
  refine ⟨fun j B x => u j B (push x),fun j B hb x z same => du j B hb _ _
    (fun i hi => congrArg (e i) (same i hi)),fun x => ?_,fun j B hb x hx => ?_⟩
  · rw [← full,padded,ite_eq_left (image x)]
    exact congrArg T (back x).symm
  · change u j B (push x) = a j B x
    rw [pin j B hb (push x) (fun i hi => (mem_filter.mp (hx i hi)).2)]
    simp only [lift,ite_eq_left (show ∀ i ∈ B, push x i ∈ Set.range (e i) from
      fun i _ => image x i),back]

variable [Fintype I] [Nonempty I]

/-- The precise one-list guard, including the rank required on every box. -/
theorem guard_box [∀ i, Fintype (Y i)] (F : Type) [Field F] (p : Fin l → Pattern I)
    (hp : ∀ k, 1 < (p k).parts.card) (φ : ∀ i, Fin (l+1) ↪ Y i)
    (S : ∀ i, Finset (Y i)) {R : Set (Pattern I)} (hr : R.Nonempty)
    (nontrivial : ∀ P ∈ R, 1 < P.parts.card) :
    rank hr (Rect.keep S (guard F (fun i => φ i))) =
      Fintype.card {v // ∀ i, φ i v ∈ S i} ∧
    (Extends S (guard F (fun i => φ i)) p → ∀ i v, φ i v ∈ S i) :=
  ⟨guard_rank _ (fun i => (φ i).injective) hr nontrivial S,
    fun h => guard_forces _ (fun i => (φ i).injective) hp (Fintype.card_fin _) S h.back⟩

/-- Pad exactly the two small sides. Other sides are only relabelled. -/
abbrev Pad (X : I → Type) [∀ i, Fintype (X i)] (l : ℕ) (i : I) :=
  Fin (max (l+1) (Fintype.card (X i)))

def put (X : I → Type) [∀ i, Fintype (X i)] (l : ℕ) (i : I) : X i ↪ Pad X l i where
  toFun x := Fin.castLE (le_max_right _ _) (Fintype.equivFin (X i) x)
  inj' := (Fin.castLE_injective _).comp (Fintype.equivFin _).injective

def diag (X : I → Type) [∀ i, Fintype (X i)] (l : ℕ) (i : I) : Fin (l+1) ↪ Pad X l i where
  toFun := Fin.castLE (le_max_left _ _)
  inj' := Fin.castLE_injective _

def attach (T : J → (∀ i, X i) → F) (l : ℕ) : Option J → (∀ i, Pad X l i) → F
  | none => guard F (fun i => diag X l i)
  | some j => padded (put X l) (T j)

theorem attach_binary (T : J → (∀ i, X i) → F) (l : ℕ)
    (binary : ∀ j x, T j x = 0 ∨ T j x = 1) (j : Option J) (y : ∀ i, Pad X l i) :
    attach T l j y = 0 ∨ attach T l j y = 1 := by
  cases j with
  | some j => simp only [attach,padded]; split; exact binary _ _; exact .inl rfl
  | none =>
    simp only [attach,guard]
    by_cases h : ∃ v, ∀ i, y i = diag X l i v
    · right
      obtain ⟨v,hv⟩ := h
      obtain ⟨i⟩ := ‹Nonempty I›
      rw [sum_eq_single v,ite_eq_left hv]
      · exact fun w _ ne => ite_eq_right fun hw => ne ((diag X l i).injective ((hw i).symm.trans (hv i)))
      · simp
    · left
      exact sum_eq_zero fun w _ => ite_eq_right (fun hw => h ⟨w,hw⟩)

/-- From the second-list test on unpadded data, produce a single common list
for the data plus one binary guard. No condition on retained groups is needed. -/
theorem attach_force {p : Fin l → Pattern I} {T : J → (∀ i, X i) → F}
    (a b : I) (hp : ∀ k, 1 < (p k).parts.card)
    (ca : Fintype.card (X a) ≤ l+1) (cb : Fintype.card (X b) ≤ l+1)
    (wide : ∀ i, i ≠ a → i ≠ b → l+1 ≤ Fintype.card (X i))
    (data : ∀ S : ∀ i, Finset (X i), (∀ j, Extends S (T j) p) →
      (∀ i, (S i).Nonempty) → (∀ s, s ∈ S a) → (∀ t, t ∈ S b) → ∀ i v, v ∈ S i)
    (S : ∀ i, Finset (Pad X l i)) (ext : ∀ j, Extends S (attach T l j) p) :
    ∀ i v, v ∈ S i := by
  have forced := guard_forces (F := F) (fun i => diag X l i) (fun i => (diag X l i).injective)
    hp (Fintype.card_fin _) S (ext none).back
  have small (i : I) (hi : Fintype.card (X i) ≤ l+1) (v : Pad X l i) : v ∈ S i := by
    let w : Fin (l+1) := ⟨v.val,by simpa [max_eq_left hi] using v.isLt⟩
    exact forced i w
  have onto (i : I) (hi : l+1 ≤ Fintype.card (X i)) (v : Pad X l i) : ∃ z, put X l i z = v := by
    let w : Fin (Fintype.card (X i)) := ⟨v.val,by simpa [max_eq_right hi] using v.isLt⟩
    refine ⟨(Fintype.equivFin _).symm w,?_⟩
    apply Fin.ext
    simp [put,w]
  let B := pre (put X l) S
  have ha (z) : z ∈ B a := (mem_pre _ _ _ _).mpr (small a ca _)
  have hb (z) : z ∈ B b := (mem_pre _ _ _ _).mpr (small b cb _)
  have base (i : I) : (B i).Nonempty := by
    by_cases h : i = a
    · subst i; exact ⟨_,ha (Classical.arbitrary _)⟩
    by_cases k : i = b
    · subst i; exact ⟨_,hb (Classical.arbitrary _)⟩
    obtain ⟨z,hz⟩ := onto i (wide i h k) (diag X l i 0)
    exact ⟨z,(mem_pre _ _ _ _).mpr (hz.symm ▸ forced i 0)⟩
  have full := data B (fun j => (ext (some j)).unpad (put X l)) base ha hb
  intro i v
  by_cases h : i = a
  · subst i; exact small a ca v
  by_cases k : i = b
  · subst i; exact small b cb v
  obtain ⟨z,rfl⟩ := onto i (wide i h k) v
  exact (mem_pre _ _ _ _).mp (full i z)

#check Extends.unpad
#print axioms Extends.unpad
#check guard_box
#print axioms guard_box
#check attach_binary
#print axioms attach_binary
#check attach_force
#print axioms attach_force
end SliceCore.Block.Joint.TwoList
