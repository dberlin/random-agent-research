module
public import FoolProofLMN

@[expose] public section
noncomputable section
namespace Oracle.PH.Fool
variable {n w d u m : ℕ}

def steps (d u : ℕ) := (u+d+20)^3
def cutoff (d u : ℕ) := colors (steps d u) ^ (d+1) * steps d u
def overhead (u m : ℕ) := 8*(u+2) + 2*(m+1+u*m)

def degree : ℕ → ℕ → ℕ
  | 0, u => u+3
  | d+1, u => degree d (overhead u (cutoff d u))

theorem scale_down {a : ℚ} {i j k : ℕ} (ha : a ≤ 2^i) (he : i+j ≤ k) :
    a * reserve k ≤ reserve j := by
  apply (mul_le_mul_of_nonneg_right ha (reserve_pos _).le).trans
  apply (mul_le_mul_of_nonneg_left (reserve_anti he) (by positivity : (0:ℚ) ≤ 2^i)).trans
  unfold reserve
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem extra_bit {a : ℚ} {i : ℕ} (h : a ≤ 2^i) : 1+a ≤ 2^(i+1) := by
  rw [pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n := i)]

theorem scaled_lmn (hw : w ≤ 2^(u+2)) {f : Test n} (h : Form w (d+1) f) :
    tail (cutoff d u) (val f) ≤ reserve (8*(u+2)) := by
  have ht : 1 ≤ steps d u := by unfold steps; exact Nat.one_le_pow _ _ (by omega)
  apply (lmn ht h).trans
  have hc : (colors (steps d u) : ℚ) ≤ 2^(u+d+25) := by
    have hb := cube_power (u+d+20) (by omega)
    have hp : 0 < 2^(u+d+20) := by positivity
    have he : colors (steps d u) ≤ 2^(u+d+25) := by
      unfold colors steps
      rw [show u+d+25 = u+d+20+5 by omega,pow_add]
      norm_num; omega
    exact_mod_cast he
  have hh : (w : ℚ)+1 ≤ 2^(u+2+1) := by
    rw [add_comm]; exact extra_bit (by exact_mod_cast hw)
  have hb := pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ (colors (steps d u) : ℚ) * (w+1))
    (mul_le_mul hc hh (by positivity) (by positivity)) (d+1)
  rw [← pow_add,← pow_mul] at hb
  apply scale_down hb
  unfold steps
  nlinarith [show 0 ≤ u^3 by positivity,show 0 ≤ d^3 by positivity,
    show 0 ≤ u*d^2 by positivity,show 0 ≤ d*u^2 by positivity]

theorem gate_budget {S T : ℕ} (hs : S ≤ 2^(u+2)) (ht : T ≤ 2^(m+1+u*m)) :
    (1+S : ℚ) * (1+S*T : ℚ)^2 * reserve (overhead u m) +
      2*(S : ℚ)^3 * reserve (8*(u+2)) ≤ reserve u := by
  have h₁ : (S : ℚ) ≤ 2^(u+2) := by exact_mod_cast hs
  have h₂ : (T : ℚ) ≤ 2^(m+1+u*m) := by exact_mod_cast ht
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [← pow_add] at h₃
  have ha := mul_le_mul (extra_bit h₁) (pow_le_pow_left₀ (by positivity) (extra_bit h₃) 2)
    (by positivity) (by positivity)
  rw [← pow_mul,← pow_add] at ha
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3)
    (by norm_num : (0:ℚ) ≤ 2)
  rw [← pow_mul,← pow_succ'] at hb
  have h₄ := scale_down (j := u+1) (k := overhead u m) ha (by unfold overhead; omega)
  have h₅ := scale_down (j := u+1) (k := 8*(u+2)) hb (by omega)
  exact (add_le_add h₄ h₅).trans_eq (by rw [reserve_step]; ring)

def Poly (p : ℕ → ℕ) := ∃ c : ℕ, Later fun u => p u ≤ u^c

theorem Poly.id : Poly (fun u => u) := ⟨1,0,fun _ _ => by simp⟩
theorem Poly.const (a : ℕ) : Poly (fun _ => a) := ⟨1,a,fun _ h => by simpa using h⟩

theorem Poly.add {p q : ℕ → ℕ} (hp : Poly p) (hq : Poly q) : Poly (fun u => p u+q u) := by
  obtain ⟨a,A,hA⟩ := hp
  obtain ⟨b,B,hB⟩ := hq
  refine ⟨a+b+1,A+B+2,fun u hu => ?_⟩
  have h₁ := (hA u (by omega)).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h₂ := (hB u (by omega)).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  dsimp only
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

theorem Poly.mul {p q : ℕ → ℕ} (hp : Poly p) (hq : Poly q) : Poly (fun u => p u*q u) := by
  obtain ⟨a,A,hA⟩ := hp
  obtain ⟨b,B,hB⟩ := hq
  exact ⟨a+b,A+B,fun u hu => by dsimp only; rw [pow_add]; exact Nat.mul_le_mul (hA u (by omega)) (hB u (by omega))⟩

theorem Poly.pow {p : ℕ → ℕ} (hp : Poly p) (a : ℕ) : Poly (fun u => p u ^ a) := by
  obtain ⟨b,B,hB⟩ := hp
  exact ⟨b*a,B,fun u hu => by dsimp only; rw [pow_mul]; exact Nat.pow_le_pow_left (hB u hu) _⟩

theorem degree_poly (d : ℕ) {p : ℕ → ℕ} (hp : Poly p) : Poly (fun u => degree d (p u)) := by
  induction d generalizing p with
  | zero => exact hp.add (.const 3)
  | succ d ih =>
    have hs : Poly (fun u => steps d (p u)) := ((hp.add (.const d)).add (.const 20)).pow 3
    have hm : Poly (fun u => cutoff d (p u)) :=
      ((((Poly.const 16).mul hs).add (.const 1)).pow (d+1)).mul hs
    exact ih (((Poly.const 8).mul (hp.add (.const 2))).add
      ((Poly.const 2).mul ((hm.add (.const 1)).add (hp.mul hm))))

#print axioms degree_poly
#print axioms scaled_lmn
end Oracle.PH.Fool
