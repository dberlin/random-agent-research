module
public import LinkedFirstAxes
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked.First
open Classical Finset PrimaryBuild
variable {O F : Type} {k : ℕ} [Field F]

abbrev Extra (k : ℕ) := B k ⊕ B k ⊕ Fin 2 ⊕ B k

def extra : Extra k → Cut Axis := Sum.elim (fun _ => single x o (by decide))
  (Sum.elim (fun _ => single y o (by decide)) (Sum.elim
    (fun _ => ⟨{x,c},by simp,o,by decide⟩) (fun _ => ⟨{y,c},by simp,o,by decide⟩)))

theorem extra_early : ∀ i : Extra k, (extra i).fixed ⊆ univ.erase o := by
  rintro (_|_|_|_) <;> simp only [extra,Sum.elim_inl,Sum.elim_inr,single] <;> decide

def anchor (j : O) : Extra k → ∀ i, Space k O i :=
  Sum.elim (fun r => tuple (.inr (.inr r)) (.inr (.inl 0)) (.inl 0) 0 j)
    (Sum.elim (fun r => tuple (.inr (.inl 0)) (.inr (.inr r)) (.inl 0) 0 j)
      (Sum.elim (fun r => tuple (.inr (.inl r)) (.inr (.inl 0)) (.inl 0) 0 j)
        (fun r => tuple (.inr (.inl 0)) (.inr (.inl r)) (.inl 0) 0 j)))

def marker (F : Type) [Field F] (j : O) (i : Extra k) := point (extra i).fixed F (anchor j i)

theorem fixed (j : O) : Fixed (extra (k := k)) (marker F j) := fun _ => dep_point _ _

variable (j : O)

theorem off_left (i : Extra k) (z : Last k) (p : ∀ i, Left k i) :
    marker F j i (viewAt (left j) (letter z) p) = 0 := by
  have hx : viewAt (left j) (letter z) p x = left j x (p x) := view_eq (A := A) (by decide) _ _ _ x (by decide)
  have hy : viewAt (left j) (letter z) p y = left j y (p y) := view_eq (A := A) (by decide) _ _ _ y (by decide)
  apply ite_eq_right
  intro h
  rcases i with i|i|i|i
  · have e := hx.symm.trans (h x (by simp [extra,single])); cases e
  · have e := hy.symm.trans (h y (by simp [extra,single])); cases e
  · have e := hx.symm.trans (h x (by simp [extra])); cases e
  · have e := hy.symm.trans (h y (by simp [extra])); cases e

theorem off_right (i : Extra k) (z : Last k) (p : ∀ i, Right k i) :
    marker F j i (viewAt (right j) (letter z) p) = 0 := by
  have hx := view_eq (A := A) (d := d) (by decide) (right j) (letter z) p x (by decide)
  have hy := view_eq (A := A) (d := d) (by decide) (right j) (letter z) p y (by decide)
  have hc := view_eq (A := A) (d := d) (by decide) (right j) (letter z) p c (by decide)
  apply ite_eq_right
  intro h
  rcases i with i|i|i|i
  · have e := hx.symm.trans (h x (by simp [extra,single])); cases e
  · have e := hy.symm.trans (h y (by simp [extra,single])); cases e
  · have e := hc.symm.trans (h c (by simp [extra])); cases e
  · have e := hc.symm.trans (h c (by simp [extra])); cases e

private theorem contains (p : ∀ i, Space k O i) (i : Extra k)
    (hit : ∀ a ∈ (extra i).fixed, anchor j i a = p a) :
    Gen extra (marker F j) (point (univ.erase o) F p) := by
  apply gen_point i (extra_early i)
  funext q
  have iff : (∀ a ∈ (extra i).fixed, q a = anchor j i a) ↔ ∀ a ∈ (extra i).fixed, q a = p a :=
    forall_congr' fun a => forall_congr' fun ha => by rw [hit a ha]
  simp only [marker,point,iff]
  split <;> rfl

theorem cover (L : Lab k) (p : Bad k) (r : Fin 1) :
    Gen extra (marker F j) (point (univ.erase o) F (L.mark j p r)) := by
  rcases p with ⟨⟨u,v⟩,bad⟩
  rcases u with u|u|u
  · rcases v with v|v|v
    · exact (bad trivial).elim
    · apply contains j _ (.inr (.inr (.inr v)))
      intro a ha; simp only [extra,Sum.elim_inr,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> rfl
    · apply contains j _ (.inr (.inl v))
      rintro a ha; obtain rfl := mem_singleton.mp (show a ∈ ({y} : Finset Axis) from ha); rfl
  · apply contains j _ (.inr (.inr (.inl u)))
    intro a ha; simp only [extra,Sum.elim_inr,Sum.elim_inl,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> rfl
  · apply contains j _ (.inl u)
    intro a ha; obtain rfl := mem_singleton.mp (show a ∈ ({x} : Finset Axis) from ha); rfl

abbrev BasisRow (k : ℕ) := V₀ k × V₀ k × C₀ k
variable {R : BasisRow k → (∀ i, Left k i) → F}

theorem supported [NeZero (t k + k)] (L : Lab k) (p : P k) (q : ∀ i, Space k O i)
    (bad : ¬ (L.guard j).good (q x,q y)) : rows A R (left j) letter p q = 0 := by
  apply mul_eq_zero_of_left
  apply ite_eq_right
  intro hit
  obtain ⟨u,hu⟩ := hit x (by decide)
  obtain ⟨v,hv⟩ := hit y (by decide)
  apply bad; rw [← hu,← hv]; trivial

theorem rich [NeZero (t k + k)] (L : Lab k)
    (span : ∀ p, point A F p ∈ Submodule.span F (Set.range R)) :
    (L.guard j).Rich (rows A R (left j) letter) := by
  rintro ⟨u,v⟩ h
  change good (k := k) (u,v) at h
  rcases u with u|u <;> rcases v with v|v <;> try exact False.elim h
  refine ⟨⟨fun _ => (Sum.inl (0 : C₀ k) : C k),fun _ _ _ => Subsingleton.elim _ _⟩,fun _ => ?_⟩
  let p : ∀ i, Left k i := tuple u v (0 : C₀ k) () ()
  let q : ∀ i, Space k O i := tuple (.inl u) (.inl v) (.inl 0) 0 j
  refine ⟨q,rfl,rfl,?_⟩
  have hit : ∀ i ∈ A, q i = left j i (p i) := by
    intro i hi; simp only [A,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> rfl
  convert span_step (left_inj j) letter (span p) hit (z := 0) rfl using 2
  ext i
  rcases i with _|⟨_|_,_|_⟩ <;> simp [o,A,x,y,c,d]

#check cover
#print axioms cover
#check rich
#print axioms rich
end SliceCore.Block.Joint.TwoList.Linked.First
