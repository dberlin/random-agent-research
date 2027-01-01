module
public import SmallLowerDifference

@[expose] public section
noncomputable section
namespace PartialComposition.SmallError
open Finset
open scoped Classical
namespace Face
open Function

variable {I : Type} {p q : Cube I → ℝ} {d : ℕ}

private def mask (s : Finset I) (x : Cube I) (i : I) := if i ∈ s then x i else false

private lemma mask_degree (s : Finset I) (i : I) :
    Deg (ordinary I).coord 1 (fun x => (ordinary I).coord i (mask s x)) := by
  by_cases e : i ∈ s
  · change Deg _ 1 (fun (x : Cube I) => sgn (if i ∈ s then x i else false))
    simp only [ite_eq_left e]
    exact .var i
  change Deg _ 1 (fun (x : Cube I) => sgn (if i ∈ s then x i else false))
  simp only [ite_eq_right e]
  exact .constant _

private lemma split_mask (p : Cube I → ℝ) (s : Finset I) (i : I) (hi : i ∉ s) (x : Cube I) :
    p (mask (insert i s) x) = p (mask s x) + step i p (mask s x) * ((1+bit i x)/2) := by
  have pinned : mask (insert i s) x = update (mask s x) i (x i) := by
    funext t
    by_cases e : t = i
    · subst t; simp [mask]
    simp [mask,e]
  have off : update (mask s x) i false = mask s x := by
    funext t
    by_cases e : t = i
    · subst t; simp [mask,hi]
    exact update_of_ne e _ _
  rw [pinned,step,off,bit]
  cases x i
  · rw [off]; norm_num [sgn]
  rw [show (1+sgn true)/2 = 1 by norm_num [sgn],mul_one]
  ring

/-- Telescoping from the all-minus vertex reconstructs a polynomial from its
first differences without any extension assumption on an approximant. -/
theorem integrate [Fintype I] (h : ∀ i, Deg (ordinary I).coord d (step i p)) :
    Deg (ordinary I).coord (d+1) p := by
  have aux (s : Finset I) : Deg (ordinary I).coord (d+1) (fun x => p (mask s x)) := by
    induction s using Finset.induction_on with
    | empty =>
      have e (x : Cube I) : mask ∅ x = fun _ => false := by funext t; simp [mask]
      simp only [e]
      exact .constant _
    | @insert i s hi ih =>
      have a := (h i).subst (mask s) (mask_degree s)
      rw [mul_one] at a
      simp only [split_mask p s i hi]
      exact ih.add (a.mul (((Deg.constant 1).add (Deg.var i)).div 2))
  have e (x : Cube I) : mask univ x = x := by funext i; simp [mask]
  simpa only [e] using aux univ

/-- Unnormalized top sign coefficient with the exterior coordinates supplied by x. -/
def mixed : List I → (Cube I → ℝ) → Cube I → ℝ
  | [], f => f
  | i::is, f => mixed is (step i f)

private def Ignores (i : I) (p : Cube I → ℝ) := ∀ x b, p (update x i b) = p x

private lemma zero_mixed (l : List I) : ∀ x, mixed l (fun _ => 0) x = 0 := by
  induction l with
  | nil => exact fun _ => rfl
  | cons j l ih =>
    have a : step j (fun _ => (0:ℝ)) = (fun _ => 0) := by funext x; rw [step,sub_self]
    rw [mixed,a]
    exact ih

private lemma past (i : I) (l : List I) (h : Ignores i p) (mem : i ∈ l) :
    ∀ x, mixed l p x = 0 := by
  induction l generalizing p with
  | nil => simp at mem
  | cons j l ih =>
    by_cases hi : i = j
    · subst j
      have z : step i p = (fun _ => 0) := by
        funext x
        rw [step,h x true,h x false,sub_self]
      rw [mixed,z]
      exact zero_mixed l
    have h' : Ignores i (step j p) := by
      intro x b
      rw [step,update_comm hi,update_comm hi,h (update x j true) b,h (update x j false) b,step]
    exact ih h' ((List.mem_cons.mp mem).resolve_left hi)

theorem distinct (l : List I) (x : Cube I) (nz : mixed l p x ≠ 0) : l.Nodup := by
  induction l generalizing p with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    rw [mixed] at nz
    refine List.nodup_cons.mpr ⟨fun mem => nz (past i l ?_ mem x),ih nz⟩
    intro y b
    simp only [step,update_idem]

theorem witness [Fintype I] (h : ¬ Deg (ordinary I).coord d p) :
    ∃ l : List I, l.length = d+1 ∧ ∃ x, mixed l p x ≠ 0 := by
  induction d generalizing p with
  | zero =>
    by_contra! missed
    have mask_const (s : Finset I) (x : Cube I) : p (mask s x) = p (fun _ => false) := by
      induction s using Finset.induction_on with
      | empty =>
        have e : mask ∅ x = fun _ => false := by funext t; simp [mask]
        rw [e]
      | @insert i s hi ih =>
        have van : step i p (mask s x) = 0 := missed [i] rfl (mask s x)
        rw [split_mask p s i hi,ih,van,zero_mul,add_zero]
    have eq : p = fun _ => p (fun _ => false) := by
      funext x
      have e : mask univ x = x := by funext i; simp [mask]
      simpa only [e] using mask_const univ x
    apply h
    rw [eq]
    exact Deg.const _
  | succ d ih =>
    have miss : ¬ ∀ i, Deg (ordinary I).coord d (step i p) := fun a => h (integrate a)
    obtain ⟨i,hi⟩ := not_forall.mp miss
    obtain ⟨l,len,x,nz⟩ := ih hi
    exact ⟨i::l,by rw [List.length_cons,len],x,nz⟩

end Face

end PartialComposition.SmallError
