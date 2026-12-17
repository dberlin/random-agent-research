module
public import DepthProofBase

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Word Finset Filter
open scoped Classical

theorem trimmed_estimate {ι : Type} [Fintype ι] [DecidableEq ι] {σ : (ι → Bool) → Tape}
    (hσ : Coding σ) {w k : ℕ} {b : Bool} {f : Predicate} (hf : Shape w (k+2) b f)
    (r : ℕ) (T : TestFn ι) (B : ℝ)
    (h : ∀ g, Thin w r k b g → fair (fun x => ind (g x = T x)) ≤ B) :
    fair (fun x => ind (f (σ x) = T x)) ≤ B + (w:ℝ)^(k+1) * (1/2)^r := by
  obtain ⟨g,hg,hp⟩ := trim hσ hf r
  refine le_trans (b := fair (fun x => ind (g x = T x) + ind (g x ≠ f (σ x)))) (fair_mono ?_) ?_
  · intro x
    by_cases e : g x = f (σ x)
    · simp [e]
    · rw [ind_yes e]; exact (ind_le _).trans (le_add_of_nonneg_left (ind_pos _))
  · unfold fair; simp only [mul_add,sum_add_distrib]; exact add_le_add (h g hg) hp

def rowEquiv (m : ℕ) : Fin (topWidth m) × Fin m ≃ Fin (leafCount 1 m) :=
  finProdFinEquiv.trans (finCongr (by simp [leafCount,mul_comm]))

def rowTape {m : ℕ} (x : Fin (topWidth m) × Fin m → Bool) : Tape :=
  put empty (fun i => x ((rowEquiv m).symm i))

theorem rowTape_read {m : ℕ} (x : Fin (topWidth m) × Fin m → Bool) (i : Fin (topWidth m))
    (j : Fin m) : rowTape x (i*m+j) = x (i,j) := by
  have he : ((rowEquiv m (i,j)) : ℕ) = i*m+j := by
    change (j:ℕ)+m*i = _; ring
  rw [← he,rowTape,put_empty,Equiv.symm_apply_apply]

theorem rowCoding (m : ℕ) : Coding (@rowTape m) := by
  intro q
  rcases put_coding (leafCount 1 m) q with ⟨b,h⟩|⟨j,h⟩
  · exact Or.inl ⟨b,fun x => h _⟩
  · exact Or.inr ⟨(rowEquiv m).symm j,fun x => h (fun i => x ((rowEquiv m).symm i))⟩

theorem row_target (m : ℕ) (side : Bool) (x : Fin (topWidth m) × Fin m → Bool) :
    readOnce 1 m side (rowTape x) = tribes side x := by
  have e : levels (midWidth m) (bottomRow 1 m (rowTape x)) 1 (topWidth m) 0 true = true ↔
      ∃ i, ∀ j, x (i,j) = true := by
    simp only [levels,gate_or,bottomRow,Nat.zero_mul,zero_add,show decide (1%2 = 0) = false by decide,
      Bool.false_eq_true,ite_false,Seed.all_gate]
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i,hi⟩,fun j => (rowTape_read x ⟨i,hi⟩ j).symm.trans (h _ j.isLt)⟩
    · rintro ⟨i,h⟩
      exact ⟨i,i.isLt,fun j hj => (rowTape_read x i ⟨j,hj⟩).trans (h _)⟩
  by_cases h : ∃ i, ∀ j, x (i,j) = true
  · cases side <;> simp [readOnce,tribes,h,e.mpr h]
  · have h' := Bool.eq_false_iff.mpr (mt e.mp h)
    cases side <;> simp [readOnce,tribes,h,h']

theorem depth_two_finite (m w r : ℕ) (hm : 1 ≤ m) (side : Bool) (f : Predicate)
    (hf : Shape w 2 (!side) f) :
    (prob (leafCount 1 m) (fun A => f A == readOnce 1 m side A) : ℝ) ≤
      1/2 + |(1-δ m)^topWidth m - 1/2| + r*δ m + w*δ r := by
  rw [prob_fair,fair_reindex (rowEquiv m)]
  change fair (fun x => ind ((f (rowTape x) == readOnce 1 m side (rowTape x)) = true)) ≤ _
  simp only [beq_iff_eq,row_target]
  have h := trimmed_estimate (rowCoding m) (k := 0) hf r (tribes side)
    (1/2 + |(1-δ m)^topWidth m - 1/2| + r*δ m) (fun g hg => by
      simpa only [Fintype.card_fin] using tribes_bound (ι := Fin (topWidth m)) (f := g) (side := side) hm hg)
  simpa only [Nat.zero_add,pow_one,δ] using h

theorem shrink {a b m : ℕ} (h : a + b ≤ m) : (2:ℝ)^a * δ m ≤ δ b := by
  refine (mul_le_mul_of_nonneg_left (δmono h) (by positivity : (0:ℝ) ≤ 2^a)).trans ?_
  rw [δ,pow_add,← mul_assoc,← δ,δmul,one_mul]; exact le_rfl

theorem depth_two (side : Bool) : ∃ c : ℕ, 0 < c ∧ Later fun m => ∀ f : Predicate,
    localTo (leafCount 1 m) f → Shape (2^(2^(m/c))) 2 (!side) f →
    prob (leafCount 1 m) (fun A => f A == readOnce 1 m side A) ≤ 1/2 + reserve (m/c) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (top_close 0)
  obtain ⟨M,hM⟩ := power_growth 3 4 (by decide)
  refine ⟨4,by decide,N+M+16,fun m hm f _ hf => ?_⟩
  let j := m/4
  have hj : 4 ≤ j := by unfold j; omega
  let r := 2^j + 2^j
  have e := depth_two_finite m (2^(2^j)) r (by omega) side f hf
  have h₁ : |(1-δ m)^topWidth m-1/2| ≤ δ (j+1) := by
    have h : ((m:ℝ)+2)^3 ≤ 2^j := by
      exact_mod_cast (show (m+2)^3 ≤ 2^j by have := hM m (by omega); unfold j; omega)
    exact (hN m (by omega)).trans ((mul_le_mul_of_nonneg_right h (δpos m).le).trans
      (shrink (by unfold j; omega)))
  have h₂ : (r:ℝ)*δ m ≤ δ (j+2) := by
    have hr : r = 2^(j+1) := by rw [pow_succ,mul_two]
    rw [hr]; push_cast; exact shrink (by unfold j; omega)
  have h₃ : ((2^(2^j):ℕ):ℝ)*δ r ≤ δ (j+2) := by
    have h : j+2 ≤ 2^j := by
      obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [hl,pow_succ]; have := Nat.lt_two_pow_self (n := l); omega
    push_cast; exact shrink (by unfold r; omega)
  have h₄ : δ (j+1) + δ (j+2) + δ (j+2) = δ j := by unfold δ; rw [pow_add,pow_add]; ring
  have hh : (prob (leafCount 1 m) (fun A => f A == readOnce 1 m side A) : ℝ) ≤ 1/2 + δ j := by
    linarith only [e,h₁,h₂,h₃,h₄]
  unfold δ j at hh
  unfold reserve
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hh

#print axioms depth_two_finite
#print axioms depth_two
end Oracle.PH.Depth
end
