module

public import WorstRaw
import all ParityExtend

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Interpolate Finset ParityPrice
open scoped Classical
variable {m k : ℕ} {X : Table m k}

private def free (J : Finset (Fin k)) (x : Fin (k+1) → Bool) (j : Fin k) :=
  if j ∈ J then false else x j.succ

private def probe (X : Table m k) (J : Finset (Fin k)) (y : Col m)
    (x : Fin (k+1) → Bool) (i : Fin m) := raw X (free J x) i ^^ (x 0 && y i)

private lemma probe_affine (J : Finset (Fin k)) (y : Col m)
    (a b c : Fin (k+1) → Bool) (i : Fin m) :
    probe X J y (fun j => a j ^^ b j ^^ c j) i =
      (probe X J y a i ^^ probe X J y b i ^^ probe X J y c i) := by
  have e : free J (fun j => a j ^^ b j ^^ c j) = fun j => free J a j ^^ free J b j ^^ free J c j := by
    funext j; unfold free; split <;> rfl
  unfold probe
  rw [e,raw_add,raw_add]
  cases y i <;> simp only [Bool.and_false,Bool.and_true,Bool.false_xor,Bool.xor_comm,Bool.xor_left_comm,
    Bool.xor_assoc]

private lemma obstruct (X : Table m k) (J : Finset (Fin k)) (y : Col m)
    (bad : ¬∃ z, raw X z = y ∧ ∀ j ∈ J, z j = false) :
    ∃ S, line X S ⊆ J ∧ (∏ i ∈ S, -sgn (y i)) = -1 := by
  have det (a b) (same : ∀ i ∈ univ, probe X J y a i = probe X J y b i) :
      (a : Fin (k+1) → Bool) 0 = b 0 := by
    by_contra ne
    apply bad
    refine ⟨fun j => free J a j ^^ free J b j,?_,fun j hj => by simp [free,hj]⟩
    funext i
    have h := same i (mem_univ _)
    rw [raw_add]
    unfold probe at h
    revert h
    generalize raw X (free J a) i = u
    generalize raw X (free J b) i = v
    exact (by decide : ∀ a b t u v : Bool, a ≠ b →
      (u ^^ (a && t)) = (v ^^ (b && t)) → (u ^^ v) = t) _ _ _ _ _ ne
  obtain ⟨S,_,s,_,rep⟩ := extend_bits (probe X J y) (probe_affine J y) univ
    (fun x => x 0) (fun _ _ _ => rfl) det
  have at_zero : s = -1 := by
    have e := rep (fun _ => false)
    have z : free J (fun _ => false) = fun _ => false := by funext j; simp [free]
    simp [probe,z,raw_zero,sgn] at e
    linarith
  subst s
  refine ⟨S,?_,?_⟩
  · intro j hj
    by_contra out
    let x : Fin (k+1) → Bool := Fin.cases false fun z => decide (z = j)
    have z : free J x = fun z => decide (z = j) := by
      funext z
      by_cases h : z = j
      · subst z; simp [free,x,out]
      simp [free,x,h]
    have e := rep x
    have hz : x 0 = false := rfl
    simp only [probe,z,hz,Bool.false_and,Bool.xor_false,column_test] at e
    have l := (mem_filter.mp hj).2
    rw [l] at e
    norm_num [sgn] at e
  · let x : Fin (k+1) → Bool := Fin.cases true fun _ => false
    have z : free J x = fun _ => false := by funext j; simp [free,x]
    have hz : x 0 = true := rfl
    simpa [probe,z,hz,raw_zero,sgn] using rep x

/-- Below the nonsingleton threshold the only possible obstruction to
    erasing the coordinates in J is one completely contained row. -/
theorem pinned (h : Separated X) {J : Finset (Fin k)} (small : 100*J.card < 42*k)
    (y : Col m) (ok : ∀ i, line X {i} ⊆ J → y i = false) :
    ∃ z, raw X z = y ∧ ∀ j ∈ J, z j = false := by
  by_contra bad
  obtain ⟨S,sub,neg⟩ := obstruct X J y bad
  have pos : S.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e,prod_empty] at neg
    norm_num at neg
  have hi : S.card < 2 := by
    by_contra! big
    have := h.other S big
    have := card_le_card sub
    omega
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 from by have := card_pos.mpr pos; omega)
  norm_num [ok i sub,sgn] at neg

end PartialComposition.Secret.Linear.Worst
