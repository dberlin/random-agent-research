module

public import RankPartial

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart Cube MvPolynomial

variable {k : ℕ} {F X : Type*} [Field F] [Fintype X]

abbrev RingOf (s : Finset (Fin k)) (X F : Type*) [Field F] := Poly (↥s) X F

def slot {s : Finset (Fin k)} (j : s) : Axis k := some j.val

def roles (s : Finset (Fin k)) := (univ : Finset (↥s)).toList.map slot

theorem nodup_roles (s : Finset (Fin k)) : (roles s).Nodup :=
  List.Nodup.map (fun _ _ h => Subtype.ext (Option.some.inj h)) (nodup_toList _)

theorem length_roles (s : Finset (Fin k)) : (roles s).length = s.card := by simp [roles]

def dirs (s : Finset (Fin k)) (X F : Type*) [Field F] : Directions (Axis k) X (RingOf s X F) where
  D j b p := match j with
    | none => 0
    | some i => if h : i ∈ s then pderiv (⟨i,h⟩,b) p else 0
  add j b p q := by cases j <;> simp; split <;> simp
  mul j b p q := by
    cases j with
    | none => simp
    | some i =>
      by_cases h : i ∈ s
      · simp only [h,↓reduceDIte]; exact MvPolynomial.pderiv_mul
      · simp [h]

def read (s : Finset (Fin k)) (R : Tensor k X (RingOf s X F)) (x : Axis k → X) :=
  eval 0 ((dirs s X F).mixed (roles s) x (R x))

def affine (s : Finset (Fin k)) (a : Fin k → X → F) (j : Fin k) (b : X) : RingOf s X F :=
  (if h : j ∈ s then MvPolynomial.X (⟨j,h⟩,b) else 0) + C (a j b)

def form (s : Finset (Fin k)) (T : Tensor k X F) (a : Fin k → X → F) (x : Axis k → X) :=
  ∑ w : s → X, C (T (fill s x w)) * ∏ j : s, affine s a j (w j)

variable {s : Finset (Fin k)}

omit [Fintype X] in
theorem translated (x : Axis k → X) (p : RingOf s X F) (t : List ↥s) :
    (dirs s X F).mixed (t.map slot) x p =
      (polynomialDirections (↥s) X F).mixed t (x ∘ slot) p := by
  induction t generalizing p with
  | nil => rfl
  | cons j t ih =>
    rw [List.map_cons,Directions.mixed,Directions.mixed,ih]
    simp [dirs,slot,j.property,polynomialDirections]

omit [Fintype X] in
theorem entry_of (R : Tensor k X (RingOf s X F)) (x : Axis k → X)
    (dep : ∀ w, R (fill s x w) = R x) (w : s → X) :
    read s R (fill s x w) = eval 0 ((polynomialDirections (↥s) X F).mixed univ.toList w (R x)) := by
  have eq : fill s x w ∘ slot = w := by ext j; simp [slot,fill,j.property]
  rw [read,roles,dep,translated,eq]

theorem jet_read (o : X) (R : Tensor k X (RingOf s X F)) (x : Axis k → X)
    (dep : ∀ w, R (fill s x w) = R x) (z : Fin k → X → F) :
    jet (fun j : s => z j) univ.toList (R x) = part s (read s R) z x := by
  rw [contraction o,part]
  exact sum_congr rfl fun w _ => by rw [entry_of R x dep,mul_comm]

theorem recover (T : Tensor k X F) (a : Fin k → X → F) : read s (form s T a) = T := by
  let d := dirs s X F
  let l (j : s) := affine s a j
  have slope (i : s) (b : X) (j : s) (c : X) :
      d.D (slot i) b (l j c) = if i = j ∧ b = c then 1 else 0 := by
    simp [d,slot,dirs,l,affine,i.property,j.property,pderiv_X,Pi.single_apply,eq_comm]
  funext x
  let w (y : s → X) := (C (T (fill s x y)) : RingOf s X F)
  have hc (y : s → X) (j : s) (b : X) : d.D (slot j) b (w y) = 0 := by
    simp [d,dirs,slot,w]
  have h := d.extract_sum slot l slope univ.toList (nodup_toList _) (fun j => by simp) x w hc
  have eq : fill s x (x ∘ slot) = x := by
    funext j; cases j with
    | none => rfl
    | some j => by_cases e : j ∈ s <;> simp [fill,slot,e]
  change eval 0 (d.mixed (univ.toList.map (slot (s := s))) x (∑ y, w y * ∏ j, l j (y j))) = _
  rw [h]; simp [w,eq]

def frozen (s : Finset (Fin k)) : Set (Axis k) := (Set.range (slot (s := s)))ᶜ

theorem locality (T : Tensor k X F) (a : Fin k → X → F) : On (frozen s) (form s T a) := by
  intro x y e
  apply sum_congr rfl
  intro w _
  have h : fill s x w = fill s y w := by
    funext j
    cases j with
    | none => exact e none (by simp [frozen,slot])
    | some j =>
      by_cases m : j ∈ s
      · simp [fill,m]
      · rw [fill,fill,dite_eq_right m,dite_eq_right m]; exact e _ (by simp [frozen,slot,m])
  rw [h]

end PartitionRank.Release
end
