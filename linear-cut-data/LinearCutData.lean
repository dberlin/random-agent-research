module
public import Growth
public import BitBound

@[expose] public section

namespace LinearCutData

variable {n : ℕ}

def scale (G : Network n) (D : ℕ) : Network n :=
  { G with a := fun i => D * G.a i, b := fun i => D * G.b i }

theorem rescale (G : Network n) {D : ℕ} (hd : 0 < D) (l m : ℕ) (x : Cut n) :
    cost (scale G D) ((l : ℝ) / D) ((m : ℝ) / D) x = raw G l m x := by
  have outer (f : Fin n → ℕ) : outside (fun i => D * f i) x = D * outside f x := by
    unfold outside
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases x i <;> simp
  have hd' : (D : ℝ) ≠ 0 := by positivity
  unfold cost raw
  change (fixedCost G x : ℝ) + _ + _ = _
  simp only [scale, outer, Nat.cast_mul, Nat.cast_add]
  field_simp

def Small (G : Network n) (M : ℕ) : Prop :=
  ∀ i, 0 < G.a i ∧ G.a i ≤ M ∧ 0 < G.b i ∧ G.b i ≤ M ∧ G.sink i ≤ M ∧
    G.arc i i = 0 ∧ ∀ j, G.arc i j ≤ M

theorem normalize {G : Network n} {s : ℕ} (H : Bounds G s) (cover : Covered G s) :
    ∃ F : Network n, Small F (1024*s^6) ∧
    ∃ D : ℕ, D = 16*s^3 ∧ 0 < D ∧ D ≤ 1024*s^6 ∧
    ∀ x, ∃ l m : ℕ, 0 < l ∧ l < D ∧ 0 < m ∧ m < D ∧
      Exposes F x ((l : ℝ) / D) ((m : ℝ) / D) := by
  have hs := H.positive
  have h₃ : s ≤ s^3 := Nat.le_self_pow (by decide) _
  have h₄ : s^4 ≤ s^6 := Nat.pow_le_pow_right hs (by decide)
  have h₆ : s^3 ≤ s^6 := Nat.pow_le_pow_right hs (by decide)
  let D := 16*s^3
  have hd : 0 < D := by unfold D; positivity
  refine ⟨scale G D, ?_, D, rfl, hd, by unfold D; omega, ?_⟩
  · intro i
    have ha := H.aPos i
    have hb := H.bPos i
    simp only [scale]
    refine ⟨by positivity, ?_, by positivity, ?_, ?_, H.loop i, ?_⟩
    · refine (Nat.mul_le_mul_left D (H.a_le i)).trans ?_
      unfold D
      nlinarith only [h₄, Nat.zero_le (s^6)]
    · have h := (H.ratio i).trans (Nat.mul_le_mul_left _ (H.a_le i))
      refine (Nat.mul_le_mul_left D h).trans ?_
      unfold D
      nlinarith only [Nat.zero_le (s^6)]
    · have h := H.sink i
      omega
    · intro j
      have h := H.arc i j
      omega
  · intro x
    obtain ⟨l,m,pl,hl,pm,hm,win⟩ := cover x
    refine ⟨l,m,pl,by unfold D; omega,pm,by unfold D; omega,?_⟩
    intro y ne
    rw [rescale _ hd, rescale _ hd]
    exact_mod_cast win y ne

/-- With positive integral source slopes and constant nonnegative integral
    capacities, all cuts win strictly at dyadic points of the open square.
    Both network data and the common denominator have linear bit length. -/
theorem linear_data (n : ℕ) :
    ∃ G : Network n, Small G (2^(24*n+10)) ∧
    ∃ D : ℕ, D = 16^(3*n+1) ∧ 0 < D ∧ D ≤ 2^(24*n+10) ∧
    ∀ x, ∃ l m : ℕ, 0 < l ∧ l < D ∧ 0 < m ∧ m < D ∧
      Exposes G x ((l : ℝ) / D) ((m : ℝ) / D) := by
  obtain ⟨G,H,cover⟩ := raw_family n
  have eq : (2 : ℕ)^(24*n+10) = 1024*(16^n)^6 := by
    rw [pow_add, show 24*n = 4*(n*6) by ring, pow_mul, pow_mul]
    norm_num [mul_comm]
  rw [eq, pow_succ' 16 (3*n), Nat.mul_comm 3 n, pow_mul 16 n 3]
  exact normalize H cover

#print axioms linear_data
#print axioms integer_precision

end LinearCutData
