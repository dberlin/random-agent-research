module
public import AuxiliaryPencilSize
public import AuxiliaryPencilFinish
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil
open Classical Finset
variable {n m k : ℕ}

-- Match the decidable equality of `insert` in the arbitrary-ambient construction.
local instance (priority := high) (d : ℕ) : DecidableEq (Fin d) := fun _ _ => propDecidable _

private def active (n m : ℕ) : Finset (Fin (n+1)) := univ.filter fun i => i.val < m

private theorem active_step (hm : m+2 ≤ n) : active n (m+2) =
    insert ⟨m,by omega⟩ (insert ⟨m+1,by omega⟩ (active n m)) := by
  ext i
  simp [active,Fin.ext_iff]
  omega

/-- Induct on pairs of axes, doubling the requested family in the recursive
call. Alphabets on axes outside the current prefix are arbitrary. -/
theorem build {H : Type} [Fintype H] {X : Fin (n+1) → Type} [∀ i, Fintype (X i)]
    (x : Tuple X) (hm : 2 ≤ m) (hn : m ≤ n) (hk : 2 ≤ k)
    (width : ∀ i : Fin (n+1), i.val < m → Fintype.card (X i) = size k m (Fintype.card H) i.val) :
    Run X (univ.filter fun i => i.val < m) H (k^(increment m - 2)) (Fintype.card H * 4^m * k^2) := by
  change Run X (active n m) H _ _
  induction m using Nat.strong_induction_on generalizing H with
  | ind m ih =>
    have kp : 0 < k := by omega
    match m with
    | 0 | 1 => omega
    | 2 =>
      let i : Fin (n+1) := ⟨0,by omega⟩
      let j : Fin (n+1) := ⟨1,by omega⟩
      let U : Axes X ∅ i j (H × Fin k) (Fin k) := {
        fresh := by simp
        other := by simp
        ne := by simp [i,j,Fin.ext_iff]
        left := Fintype.equivOfCardEq (by rw [width i (by simp [i])]; simp [i,size])
        right := Fintype.equivOfCardEq (by rw [width j (by simp [j])]; simp [j,size]) }
      have out : ∃ m, m ∉ ({i,j} : Finset (Fin (n+1))) :=
        ⟨⟨2,by omega⟩,by simp [i,j,Fin.ext_iff]⟩
      have axes : active n 2 = {i,j} := by
        ext t
        simp only [active,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff,i,j]
        omega
      rw [axes,show increment 2 - 2 = 1 by rfl,pow_one]
      exact (run_two x U kp out).mono (Nat.mul_le_mul_right _
        (Nat.le_mul_of_pos_right _ (show 0 < 4^2 by decide)))
    | 3 =>
      let l : Fin (n+1) := ⟨0,by omega⟩
      let i : Fin (n+1) := ⟨1,by omega⟩
      let j : Fin (n+1) := ⟨2,by omega⟩
      let e : X l ≃ H × Bool := Fintype.equivOfCardEq (by
        rw [width l (by simp [l])]; simp [l,size])
      let U : Axes X {l} i j (Fin (k^2)) (Fin (k^2+1)) := {
        fresh := by simp [i,l,Fin.ext_iff]
        other := by simp [j,l,Fin.ext_iff]
        ne := by simp [i,j,Fin.ext_iff]
        left := Fintype.equivOfCardEq (by rw [width i (by simp [i])]; simp [i,size])
        right := Fintype.equivOfCardEq (by rw [width j (by simp [j])]; simp [j,size]) }
      have axes : active n 3 = {i,j,l} := by
        ext t
        simp only [active,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff,i,j,l]
        omega
      rw [axes,show increment 3 - 2 = 2 by rfl,mul_assoc]
      apply (run_three x e U (by positivity)).mono
      have : 0 < k^2 := by positivity
      exact Nat.mul_le_mul_left _ (by norm_num; omega)
    | m+4 =>
      let i : Fin (n+1) := ⟨m+2,by omega⟩
      let j : Fin (n+1) := ⟨m+3,by omega⟩
      let a := k^increment (m+2)
      let U : Axes X (active n (m+2)) i j (Fin a) (Fin (a+1)) := {
        fresh := by simp [active,i]
        other := by simp [active,j]
        ne := by simp [i,j,Fin.ext_iff]
        left := Fintype.equivOfCardEq (by rw [width i (by simp [i])]; simp [i,size,a])
        right := Fintype.equivOfCardEq (by rw [width j (by simp [j])]; simp [j,size,a]) }
      have wi (t : Fin (n+1)) (ht : t.val < m+2) :
          Fintype.card (X t) = size k (m+2) (Fintype.card (H × Bool)) t.val := by
        rw [width t (by omega)]
        simp [size,show t.val ≠ m+2 by omega,show t.val ≠ m+3 by omega]
      have prev := ih (m+2) (by omega) (H := H × Bool) (by omega) (by omega) wi
      have rank := rank_big hk (show 2 ≤ m+2 by omega)
      have step := prev.next U (by unfold a; positivity) (k^2) (k^2+1)
        (by unfold a; rw [(rank_append k m).2]; omega)
        (by unfold a; rw [(rank_append k m).2,add_mul,one_mul]; omega)
      rw [active_step (m := m+2) hn,← (rank_append k m).1]
      apply step.mono
      rw [Fintype.card_prod,Fintype.card_bool]
      exact fee_step hk m _

/-- Exact dimension and proper split, before forgetting the unused axes. -/
theorem auxiliary_exact (hm : 2 ≤ m) (hn : m ≤ n) (hk : 2 ≤ k) :
    ∃ (w : Fin (n+1) → ℕ) (J : Finset (Fin (n+1))) (l : ℕ) (c : Fin l → Cut (Fin (n+1))),
      (∀ i, 0 < w i) ∧ (∀ i, w i ≤ 4^m*k^increment i.val) ∧ (∀ i, m ≤ i.val → w i = 1) ∧
      l ≤ 4^m*k^2 ∧ J ⊆ (univ.filter fun i => i.val < m) ∧ J.Nonempty ∧
      ((univ.filter fun i => i.val < m) \ J).Nonempty ∧ (∏ i ∈ J, w i) = k^(increment m - 2) ∧
      (∀ j, (c j).fixed ⊆ (univ.filter fun i => i.val < m)) ∧
      ∀ (F : Type) [Field F], Auxiliary (fun i => Fin (w i)) (univ.filter fun i => i.val < m) J F c
        (k^(increment m - 2)) := by
  let w (i : Fin (n+1)) := size k m 1 i.val
  have pos (i) : 0 < w i := (size_bounds hk Nat.one_pos hm i.val).1
  let x : ∀ i, Fin (w i) := fun i => ⟨0,pos i⟩
  have p := build (H := Unit) (X := fun i => Fin (w i)) x hm hn hk (by intro i _; simp [w])
  rw [Fintype.card_unit,one_mul] at p
  obtain ⟨J,l,c,fee,sub,ne,proper,prod,early,aux⟩ := p.auxiliary (rank_big hk hm)
  refine ⟨w,J,l,c,pos,fun i => ?_,fun i => size_dummy k m 1 i.val,fee,sub,ne,proper,?_,early,aux⟩
  · simpa only [one_mul] using (size_bounds hk Nat.one_pos hm i.val).2
  · simpa only [Fintype.card_fin] using prod

/-- The auxiliary input to the primary induction of Theorem 22. -/
theorem auxiliary (hm : 2 ≤ m) (hn : m ≤ n) (hk : 2 ≤ k) :
    ∃ (w : Fin (n+1) → ℕ) (J : Finset (Fin (n+1))) (l : ℕ) (c : Fin l → Cut (Fin (n+1))),
      (∀ i, 0 < w i) ∧ (∀ i, w i ≤ 4^m*k^increment i.val) ∧ l ≤ 4^m*k^2 ∧
      J ⊆ (univ.filter fun i => i.val < m) ∧ (∀ j, (c j).fixed ⊆ (univ.filter fun i => i.val < m)) ∧
      ∀ (F : Type) [Field F], Auxiliary (fun i => Fin (w i)) (univ.filter fun i => i.val < m) J F c
        (k^(increment m - 2)) := by
  obtain ⟨w,J,l,c,pos,bound,_,fee,sub,_,_,_,early,aux⟩ := auxiliary_exact hm hn hk
  exact ⟨w,J,l,c,pos,bound,fee,sub,early,aux⟩

#check build
#print axioms build
#check auxiliary_exact
#print axioms auxiliary_exact
#check auxiliary
#print axioms auxiliary
end SliceCore.Block.Joint.TwoList.AuxPencil
