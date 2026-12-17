module
public import Extension

@[expose] public section

namespace LinearCutData

variable {n : ℕ} {G : Network n} {s : ℕ}

structure Bounds (G : Network n) (s : ℕ) : Prop where
  positive : 0 < s
  sumA : (∑ i, G.a i) ≤ 2*s
  aPos : ∀ i, 0 < G.a i
  bPos : ∀ i, 0 < G.b i
  ratio : ∀ i, G.b i ≤ s^2 * G.a i
  sink : ∀ i, G.sink i ≤ 4*s^4
  arc : ∀ i j, G.arc i j ≤ 4*s^4
  loop : ∀ i, G.arc i i = 0

theorem Bounds.a_le (H : Bounds G s) (i : Fin n) : G.a i ≤ 2*s :=
  (Finset.single_le_sum (f := G.a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans H.sumA

theorem Bounds.compensate (H : Bounds G s) (i : Fin n) :
    4*(16*s) * G.b i ≤ extra G (16*s) i := by
  unfold extra
  refine (Nat.mul_le_mul_left _ (H.ratio i)).trans ?_
  nlinarith only [Nat.zero_le (s^3 * G.a i)]

theorem Bounds.budget (H : Bounds G s) :
    8 * (∑ i, extra G (16*s) i) ≤ 2*(16*s)^4 := by
  unfold extra
  rw [← Finset.mul_sum]
  refine (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ H.sumA)).trans ?_
  exact le_of_eq (by ring)

theorem Bounds.next (H : Bounds G s) : Bounds (extend G (16*s)) (16*s) := by
  have hs := H.positive
  have he (i : Fin n) : extra G (16*s) i ≤ (16*s)^4 := by
    have hx := Finset.single_le_sum (f := extra G (16*s))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hb := H.budget
    omega
  constructor
  · positivity
  · rw [Fin.sum_univ_succ]
    simp only [extend, Fin.cons_zero, Fin.cons_succ]
    linarith only [H.sumA]
  · intro i
    cases i using Fin.cases with
    | zero => simpa [extend] using show 0 < 16*s by positivity
    | succ i => simpa [extend] using H.aPos i
  · intro i
    cases i using Fin.cases with
    | zero => simpa [extend] using show 0 < (16*s)^3 by positivity
    | succ i => simpa [extend] using H.bPos i
  · intro i
    cases i using Fin.cases with
    | zero => simp only [extend, Fin.cons_zero]; exact le_of_eq (by ring)
    | succ i =>
      simp only [extend, Fin.cons_succ]
      exact (H.ratio i).trans (by gcongr; omega)
  · intro i
    cases i using Fin.cases with
    | zero => simp only [extend, Fin.cons_zero]; omega
    | succ i =>
      simp only [extend, Fin.cons_succ]
      nlinarith only [he i, H.sink i, Nat.zero_le (s^4)]
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [extend]
      | succ j =>
        simp only [extend, Fin.cons_zero, Fin.cons_succ, back]
        have hj := he j
        omega
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [extend]
      | succ j =>
        simp only [extend, Fin.cons_succ]
        exact (H.arc i j).trans (by gcongr; omega)
  · intro i
    cases i using Fin.cases with
    | zero => simp [extend]
    | succ i => simpa [extend] using H.loop i

def Covered (G : Network n) (s : ℕ) : Prop :=
  ∀ x, ∃ l m, 0 < l ∧ l ≤ 3*s^3 ∧ 0 < m ∧ m ≤ 5*s ∧ Wins G x l m

theorem covered_next (H : Bounds G s) (old : Covered G s) :
    Covered (extend G (16*s)) (16*s) := by
  intro z
  let x : Cut n := fun i => z i.succ
  have ez : z = addBit (z 0) x := by
    funext i
    cases i using Fin.cases <;> simp [addBit, x]
  obtain ⟨l,m,pl,hl,pm,hm,win⟩ := old x
  have hs := H.positive
  have hp : 0 < s^4 := by positivity
  rw [ez]
  cases z 0 with
  | false =>
    refine ⟨l + 2*(16*s)^3,m, by positivity, ?_,pm,by omega, ?_⟩
    · nlinarith only [hl, Nat.zero_le (s^3)]
    · refine lift_win G (16*s) win false _ _
        ((∑ i, extra G (16*s) i) + ((l + 2*(16*s)^3)*(16*s) + m*(16*s)^3)) ?_ ?_
      · intro y
        rw [translation_zero, add_assoc]
      · intro y
        have low : (l + 2*(16*s)^3)*(16*s) + m*(16*s)^3 < 3*(16*s)^4 := by
          nlinarith only [Nat.mul_le_mul_right s hl, Nat.mul_le_mul_right (s^3) hm, hp]
        have eq := flip_test G (16*s) y (l + 2*(16*s)^3) m
        simp only [Bool.not_false]
        omega
  | true =>
    refine ⟨l,m + 4*(16*s),pl,?_,by positivity,by omega,?_⟩
    · nlinarith only [hl, Nat.zero_le (s^3)]
    · refine lift_win G (16*s) win true _ _ ((∑ i, extra G (16*s) i) + 3*(16*s)^4) ?_ ?_
      · intro y
        rw [translation_one G _ H.compensate, add_assoc]
      · intro y
        have le : outside (back G (16*s)) y ≤ ∑ i, extra G (16*s) i :=
          (outside_le _ _).trans (Finset.sum_le_sum (fun i _ => Nat.sub_le _ _))
        have large : 3*(16*s)^4 + outside (back G (16*s)) y <
            l*(16*s) + (m + 4*(16*s))*(16*s)^3 := by
          nlinarith only [H.budget, le, hp, Nat.zero_le (l*s), Nat.zero_le (m*s^3)]
        have eq := flip_test G (16*s) y l (m + 4*(16*s))
        simp only [Bool.not_true]
        omega

theorem raw_family (n : ℕ) : ∃ G : Network n, Bounds G (16^n) ∧ Covered G (16^n) := by
  induction n with
  | zero =>
    refine ⟨⟨Fin.elim0,Fin.elim0,Fin.elim0,Fin.elim0⟩,?_,?_⟩
    · constructor <;> simp
    · intro x
      refine ⟨1,1,by decide,by decide,by decide,by decide,?_⟩
      exact fun y ne => False.elim (ne (Subsingleton.elim y x))
  | succ n ih =>
    obtain ⟨G,H,old⟩ := ih
    rw [pow_succ']
    exact ⟨_,H.next,covered_next H old⟩

end LinearCutData
