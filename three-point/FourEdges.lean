module
public import FourModel
public import ThreeSurgery

@[expose] public section
namespace ThreePoint.Four
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {X : Rows I} {i : I} {L : List (Gate I)} {f g : Wire I}

theorem tag_bit (X : Rows I) (f : Wire I) (j : Row) :
    bit (tag X f) j = (f (X j) ^^ f (X 0)) := by
  have all : ∀ j : Row, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases all j with rfl | rfl | rfl | rfl <;> simp [bit, tag, norm]

theorem tag_eq_iff (X : Rows I) (f : Wire I) (a b : Row) :
    bit (tag X f) a = bit (tag X f) b ↔ f (X a) = f (X b) := by
  rw [tag_bit, tag_bit, Bool.xor_left_inj]

theorem tag_zero (X : Rows I) (f : Wire I) : tag X f = zero ↔ ∀ j, f (X j) = f (X 0) := by
  constructor
  · intro h j
    apply (tag_eq_iff X f j 0).mp
    rw [h]
    simp [zero, bit]
  · intro h
    simp [tag, norm, h 1, h 2, h 3, zero]

theorem signed_tag (X : Rows I) (h : Signed f g) : tag X f = tag X g := by
  obtain ⟨b,h⟩ := h
  cases b <;> simp [tag, norm, h]

theorem mem_types (X : Rows I) (av : Avail L f) (nz : tag X f ≠ zero) :
    tag X f ∈ types X L := mem_filter.mpr ⟨mem_univ _, nz, f, av, rfl⟩

theorem fixed_output (X : Rows I) (j : Row) : indicator X (X j) = true := by
  simp only [indicator, decide_eq_true_eq]; exact ⟨j,rfl⟩

theorem not_signed (X : Rows I) (nz : tag X (input i) ≠ zero) : ¬ Signed (indicator X) (input i) := by
  intro h
  exact nz ((signed_tag X h).symm.trans ((tag_zero _ _).mpr (by simp [fixed_output])))

/-- No other primary can use this same type. -/
def UniqueAt (X : Rows I) (i : I) : Prop :=
  ∀ j, tag X (input j) = tag X (input i) → j = i

def flip (i : I) (u : Point I) : Point I := fun j => if j = i then !(u i) else u j

theorem flip_off (i : I) (u : Point I) : surOff i u (flip i u) := fun j ne => by
  simp [flip, ne]

private theorem flip_twice (i : I) (u : Point I) : flip i (flip i u) = u := by
  funext j; by_cases e : j = i <;> simp [flip,e]

private def Quiet (X : Rows I) (L : List (Gate I)) (i : I) (a : Row) : Prop :=
  ∀ f, Avail L f → ¬ Signed f (input i) → f (X a) = f (flip i (X a))

private theorem mate (out : Avail L (indicator X)) (ns : ¬ Signed (indicator X) (input i))
    {a : Row} (quiet : Quiet X L i a) :
    ∃ b, X b = flip i (X a) ∧ a ≠ b ∧ Alone (types X L) (tag X (input i)) a b ∧ UniqueAt X i := by
  have pos := (quiet _ out ns).symm.trans (fixed_output X a)
  obtain ⟨b,hb⟩ := of_decide_eq_true pos
  have diff : input i (X a) ≠ input i (X b) := by rw [hb]; simp [input, flip]
  refine ⟨b,hb,fun h => diff (by rw [h]), ⟨mt (tag_eq_iff _ _ _ _).mp diff, ?_⟩, ?_⟩
  · intro u hu ne
    obtain ⟨f,af,rfl⟩ := (mem_filter.mp hu).2.2
    apply (tag_eq_iff _ _ _ _).mpr
    rw [hb]
    exact quiet f af (fun h => ne (signed_tag _ h))
  · intro j eq
    by_contra ne
    have same := (tag_eq_iff X (input j) a b).mpr (by rw [hb]; exact flip_off i _ j ne)
    rw [eq] at same
    exact diff ((tag_eq_iff _ _ _ _).mp same)

private theorem extend_pair : ∀ a b : Row, a ≠ b → ∃ c d, FourRows a b c d := by
  unfold FourRows; decide

private theorem finish_pair : ∀ a b c d : Row, FourRows a b c d →
    ∀ e : Row, e ≠ a → e ≠ b → e ≠ c → e = d := by
  unfold FourRows; decide

/-- Off an inactive edge all signals except the primary agree. The sibling
    either marks this pair against the other two rows, or disables both pairs. -/
theorem disabled_edges (inj : Function.Injective X) (out : Avail L (indicator X))
    (ns : ¬ Signed (indicator X) (input i)) {w : Wire I} (aw : Avail L w)
    (indep : ∀ {u v}, surOff i u v → w u = w v) (a : Row)
    (quiet : ∀ j, w (X j) = w (X a) →
      ∀ f, Avail L f → ¬ Signed f (input i) → f (X j) = f (flip i (X j))) :
    UniqueAt X i ∧ tag X (input i) ≠ zero ∧
    (Double (types X L) (tag X (input i)) ∨
      (tag X w ≠ zero ∧ Discount (types X L) (tag X (input i)))) := by
  obtain ⟨b,hb,ne,ab,uniq⟩ := mate out ns (a := a) (quiet a rfl)
  have nz : tag X (input i) ≠ zero := by
    intro h
    exact ab.1 (by rw [h]; simp [bit,zero])
  refine ⟨uniq,nz,?_⟩
  obtain ⟨c,d,rows⟩ := extend_pair a b ne
  have paired (u v : Row) (r : FourRows a b u v) (eq : w (X u) = w (X a)) :
      Double (types X L) (tag X (input i)) := by
    obtain ⟨e,he,ue,ae,_⟩ := mate out ns (a := u) (quiet u eq)
    have ea : e ≠ a := by
      intro h
      have := inj (show X b = X u by rw [hb, ← h, he, flip_twice])
      exact r.2.2.2.1 this
    have eb : e ≠ b := by
      intro h
      have := inj (show X a = X u by rw [← flip_twice i (X a), ← hb, ← h, he, flip_twice])
      exact r.2.1 this
    have ev := finish_pair a b u v r e ea eb ue.symm
    exact ⟨a,b,u,v,r,ab,ev ▸ ae⟩
  by_cases ec : w (X c) = w (X a)
  · exact Or.inl (paired c d rows ec)
  by_cases ed : w (X d) = w (X a)
  · exact Or.inl (paired d c ⟨ne, rows.2.2.1, rows.2.1, rows.2.2.2.2.1,
      rows.2.2.2.1, rows.2.2.2.2.2.symm⟩ ed)
  have wn : tag X w ≠ zero := by
    intro h
    have k := (tag_zero _ _).mp h
    exact ec ((k c).trans (k a).symm)
  refine .inr ⟨wn,.inr ⟨a,b,c,d,rows,ab,tag X w,mem_types X aw wn,
    (tag_eq_iff _ _ _ _).mpr ?_, (tag_eq_iff _ _ _ _).mpr ?_, mt (tag_eq_iff _ _ _ _).mp (Ne.symm ec)⟩⟩
  · rw [hb]; exact indep (flip_off i _)
  · cases h : w (X a) <;> rw [h] at ec ed <;> simp_all only [Bool.not_eq_true, Bool.not_eq_false]

theorem unused_edges (inj : Function.Injective X) (pr : Program L) (out : Avail L (indicator X))
    (avoid : Avoids i L) (ns : ¬ Signed (indicator X) (input i)) :
    UniqueAt X i ∧ tag X (input i) ≠ zero ∧ Double (types X L) (tag X (input i)) := by
  obtain ⟨one,nz,h⟩ := disabled_edges inj out ns (w := fun _ => false) (.inl ⟨false,fun _ => rfl⟩)
    (fun _ => rfl) 0 (fun _ _ => surIndependent pr avoid (flip_off _ _))
  exact ⟨one,nz,h.resolve_right fun k => k.1 (by simp [tag, norm, zero])⟩

end
end ThreePoint.Four
