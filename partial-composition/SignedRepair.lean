module
public import SignedDegree
public import SignedTail
@[expose] public section
namespace PartialComposition.Unbounded
open Finset Secret
open scoped Classical
noncomputable section

variable {I B Ω : Type} [Fintype I] [Fintype B] [Fintype Ω] {η δ : ℝ} {r : ℕ}

/-- Normalize the positive part without introducing any new support. -/
private theorem repair (φ : Ω → ℝ) (mass : ∑ y,φ y = 1) (cap : (∑ y,|φ y|) ≤ 1+η) :
    ∃ ν : Ω → ℝ, (∀ y, φ y = 0 → ν y = 0) ∧ (∑ y,|ν y|) ≤ η ∧
      (∀ y, 0 ≤ φ y + ν y) ∧ ∑ y,(φ y + ν y) = 1 := by
  let m := ∑ y,|φ y|
  have hm : 1 ≤ m := by simpa [mass] using abs_sum_le_sum_abs φ univ
  have pos : 0 < m+1 := by linarith
  let μ (y : Ω) := (|φ y| + φ y)/(m+1)
  have nn (y) : 0 ≤ μ y := div_nonneg (by linarith [neg_le_abs (φ y)]) pos.le
  have one : ∑ y,μ y = 1 := by
    unfold μ
    rw [← sum_div,sum_add_distrib,mass]
    exact div_self pos.ne'
  refine ⟨fun y => μ y - φ y,fun y h => by simp [μ,h],?_,?_,?_⟩
  · calc
      _ ≤ ∑ y, ((|φ y|-φ y)/2 + (m-1)/2 * μ y) := by
        apply sum_le_sum; intro y _
        have e : μ y - φ y = (|φ y|-φ y)/2 - (m-1)/2 * μ y := by
          have h : μ y * (m+1) = |φ y| + φ y := div_mul_cancel₀ _ pos.ne'
          linarith
        dsimp only
        rw [e]
        apply (abs_sub ..).trans
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (le_abs_self _)) (by norm_num)),
          abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ (m-1)/2) (nn y))]
      _ ≤ η := by
        rw [sum_add_distrib,← sum_div,sum_sub_distrib,mass,← mul_sum,one]
        change (m-1)/2 + (m-1)/2 * 1 ≤ η
        change m ≤ 1+η at cap
        linarith
  · intro y; dsimp only; linarith [nn y]
  · dsimp only; rw [sum_add_distrib,sum_sub_distrib,one]; ring

private theorem average_error {ε : ℝ} (μ : I → Ω → ℝ) (p : (I → Ω) → ℝ) (v : ℝ)
    (nn : ∀ i y, 0 ≤ μ i y) (one : ∀ i, ∑ y,μ i y = 1)
    (err : ∀ x, (∀ i, μ i (x i) ≠ 0) → |p x - v| ≤ ε) : |mean μ p - v| ≤ ε := by
  have total : ∑ x : I → Ω, ∏ i,μ i (x i) = 1 := by rw [← Fintype.prod_sum μ]; simp [one]
  have eq (c : ℝ) : (∑ x : I → Ω, c * ∏ i,μ i (x i)) = c := by rw [← mul_sum,total,mul_one]
  unfold mean
  rw [← eq v,← sum_sub_distrib,← eq ε]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum; intro x _
  by_cases h : ∏ i, μ i (x i) = 0
  · simp [h]
  have pos := prod_nonneg (s:=univ) fun i _ => nn i (x i)
  rw [← sub_mul,abs_mul,abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_right (err x fun i => prod_ne_zero_iff.mp h i (mem_univ _)) pos

/-- Pay one degree per exceptional block without demanding any matching
moments there. All measures stay on the actual output fibres. -/
theorem unequal_truncation (f : Promise (Cube I)) (g : I → Promise (Cube B))
    {b : ℕ} (hb : 0 < b) (E : Finset I) (free : ∀ i ∈ E, Nonconstant (g i))
    (ρ : I → ℝ) (pos : ∀ i, 0 ≤ ρ i)
    (price : ∀ i, i ∉ E → ∃ t : ℝ, 0 < t ∧ 2 ≤ t * (1+ρ i+1) ∧ b ≤ udeg (ordinary B) (g i) t)
    (charge : (∏ i, (1+17*ρ i)) ≤ (2:ℝ)^(r+1))
    {ε α : ℝ} (lo : 0 ≤ ε) (hi : ε ≤ 1/3) (room : 1/6 + ε ≤ α) :
    udeg (ordinary I) f α ≤
      udeg (blocks fun _ : I => B) (composition f g) ε / b + E.card + r := by
  have rows (i : I) : ∃ φ : Bool → Cube B → ℝ, (∀ β, ∑ y,φ β y = 1) ∧
      (i ∉ E → ∀ m, Deg (ordinary B).coord (b-1) m →
        ∑ y,φ true y*m y = ∑ y,φ false y*m y) ∧
      (∀ β y, φ β y ≠ 0 → g i y = some β) ∧ ∀ β, (∑ y,|φ β y|) ≤ 1+ρ i := by
    by_cases h : i ∈ E
    · choose x hx using free i h
      refine ⟨fun β y => if y = x β then 1 else 0, by simp, fun he => (he h).elim, ?_, ?_⟩
      · intro β y hy
        by_cases eq : y = x β
        · exact eq.symm ▸ hx β
        · simp [eq] at hy
      · intro β; simpa [apply_ite (abs : ℝ → ℝ)] using pos i
    obtain ⟨t,ht,hp,hd⟩ := price i h
    obtain ⟨φ,mass,same,supp,cap⟩ := priced_halves (g i) (b:=b-1) ht hp (by omega)
    exact ⟨φ,mass,fun _ => same,supp,cap⟩
  choose φ mass same supp cap using rows
  choose ν zero cost nn one using fun i β => repair (φ i β) (mass i β) (cap i β)
  obtain ⟨p,deg,err⟩ := udeg_spec (blocks fun _ : I => B) (composition f g) lo
  let T := (univ : Finset I).powerset.filter (fun S => S.card ≤ r)
  let q (S : Finset I) (z : Cube I) := mean (chooseRows (fun i => φ i (z i)) (fun i => ν i (z i)) S) p
  apply udeg_le
  refine ⟨Deg.sum T q (fun S h => (signed_degree hb φ ν E same S deg).mono
    (Nat.add_le_add_left (mem_filter.mp h).2 _)),?_⟩
  intro z w hz
  have good (x : I → Cube B) (h : ∀ i,φ i (z i) (x i) ≠ 0 ∨ ν i (z i) (x i) ≠ 0) :
      |p x - sgn w| ≤ ε := by
    apply err
    refine (Spectral.complete_value f (z:=z) ?_).trans hz
    intro i
    exact supp i _ _ (fun e => (h i).elim (fun a => a e) (fun a => a (zero i _ _ e)))
  let μ := fun i y => φ i (z i) y + ν i (z i) y
  have avg : |mean μ p - sgn w| ≤ ε := by
    apply average_error μ p _ (fun i => nn i (z i)) (fun i => one i (z i))
    intro x h; apply good; intro i
    exact Or.inl fun e => h i (by simp [μ,e,zero i _ _ e])
  have tail : |(∑ S ∈ T,q S z) - mean μ p| ≤ 1/6 := by
    apply signed_tail (fun i => φ i (z i)) (fun i => ν i (z i)) p pos
      (fun i => cap i (z i)) (fun i => cost i (z i)) _ charge
    intro x h
    have t := abs_sub_le (p x) (sgn w) 0
    rw [sub_zero,sub_zero,abs_sgn] at t
    linarith [good x h]
  exact (abs_sub_le _ (mean μ p) _).trans ((add_le_add tail avg).trans room)

theorem signed_truncation (f : Promise (Cube I)) (g : Promise (Cube B))
    (pos : 0 ≤ η) (inner : 0 < δ) (price : 2 ≤ δ * (1+η+1))
    (charge : (1+17*η)^Fintype.card I ≤ (2:ℝ)^(r+1))
    (hb : 0 < udeg (ordinary B) g δ) :
    udeg (ordinary I) f (1/2) ≤
      udeg (blocks fun _ : I => B) (composition f fun _ => g) (1/3) / udeg (ordinary B) g δ + r := by
  simpa using unequal_truncation f (fun _ => g) (r:=r) hb ∅ (by simp) (fun _ => η)
    (fun _ => pos) (fun _ _ => ⟨δ,inner,price,le_rfl⟩) (by simpa using charge)
    (by norm_num : (0:ℝ) ≤ 1/3) le_rfl (by norm_num : (1:ℝ)/6 + 1/3 ≤ 1/2)

#check unequal_truncation
#print axioms unequal_truncation
#check signed_truncation
#print axioms signed_truncation
end
end PartialComposition.Unbounded
