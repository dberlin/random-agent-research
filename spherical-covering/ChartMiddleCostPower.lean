module

public import ChartMiddleCostTable
public import ChartMiddleHats

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost
open ChartGaussian.Dirichlet ChartGaussian.Inversion ChartGaussian.TestData ChartGaussian.Envelope

variable {n k j : ℕ} {p : Pattern}

/- The first four complete Bell polynomials compress the `n^4` ordered
bumps into four additive statistics of the exponents. -/
namespace Power

def delta (f : ℕ → ℤ) (x : ℕ) := f (x+2)-f x

def A (x : ℕ) : ℤ := (x+1:ℤ)*(x+2:ℤ)
def B (x : ℕ) := A x * delta A x
def C (x : ℕ) := A x * (delta A x ^ 2 + delta B x)
def D (x : ℕ) := A x * (delta A x ^ 3 + 3*delta A x * delta B x + delta C x)

def stat (v : Fin n → ℕ) (f : ℕ → ℤ) := ∑ i, f (v i)
def base (v : Fin n → ℕ) : ℤ := ∏ i, ((v i).factorial:ℤ)

lemma bump_stat (v : Fin n → ℕ) (f : ℕ → ℤ) (i : Fin n) :
    stat (bump v i) f = stat v f + delta f (v i) := by
  have eq (j : Fin n) : f (bump v i j) = f (v j) + if j = i then delta f (v i) else 0 := by
    by_cases h : j = i <;> simp [h,bump,delta]
  simp [stat,eq,Finset.sum_add_distrib]

lemma bump_base (v : Fin n → ℕ) (i : Fin n) : base (bump v i) = base v * A (v i) := by
  have eq (j : Fin n) : ((bump v i j).factorial:ℤ) = (v j).factorial *
      (if j = i then A (v i) else 1) := by
    by_cases h : j = i
    · simp only [h,bump,ite_true,A,Nat.factorial_succ]; push_cast; ring
    · simp [bump,h]
  simp only [base,eq,Finset.prod_mul_distrib]
  simp

lemma m0 (v : Fin n → ℕ) : (momentA v 0:ℤ) = base v := by simp [momentA,base]

lemma m1 (v : Fin n → ℕ) : (momentA v 1:ℤ) = base v * stat v A := by
  rw [momentA,Nat.cast_sum]
  simp only [m0,bump_base,stat,Finset.mul_sum]

lemma m2 (v : Fin n → ℕ) : (momentA v 2:ℤ) = base v * (stat v A ^ 2 + stat v B) := by
  rw [momentA,Nat.cast_sum]
  have eq (i : Fin n) : (momentA (bump v i) 1:ℤ) = base v *
      (stat v A * A (v i) + B (v i)) := by
    rw [m1,bump_base,bump_stat]; unfold B; ring
  simp only [eq,← Finset.mul_sum,Finset.sum_add_distrib,stat,sq]

lemma m3 (v : Fin n → ℕ) : (momentA v 3:ℤ) = base v *
    (stat v A ^ 3 + 3*stat v A*stat v B + stat v C) := by
  rw [momentA,Nat.cast_sum]
  have eq (i : Fin n) : (momentA (bump v i) 2:ℤ) = base v *
      ((stat v A^2+stat v B)*A (v i) + 2*stat v A*B (v i) + C (v i)) := by
    rw [m2,bump_base,bump_stat,bump_stat,C,B]; ring
  simp only [eq,← Finset.mul_sum,Finset.sum_add_distrib,stat]; ring

lemma m4 (v : Fin n → ℕ) : (momentA v 4:ℤ) = base v *
    (stat v A^4 + 6*stat v A^2*stat v B + 3*stat v B^2 + 4*stat v A*stat v C + stat v D) := by
  rw [momentA,Nat.cast_sum]
  have eq (i : Fin n) : (momentA (bump v i) 3:ℤ) = base v *
      ((stat v A^3+3*stat v A*stat v B+stat v C)*A (v i) +
       (3*stat v A^2+3*stat v B)*B (v i) + 3*stat v A*C (v i) + D (v i)) := by
    rw [m3,bump_base,bump_stat,bump_stat,bump_stat,D,C,B]; ring
  simp only [eq,← Finset.mul_sum,Finset.sum_add_distrib,stat]; ring

def total (n : ℕ) (p : Pattern) (f : ℕ → ℤ) := (p.map f).sum + (n-p.length:ℕ)*f 0

def moment (n : ℕ) (p : Pattern) (j : ℕ) : ℤ :=
  let a := total n p A
  let b := total n p B
  let c := total n p C
  let d := total n p D
  ((p.map Nat.factorial).prod:ℤ) * match j with
  | 0 => 1
  | 1 => a
  | 2 => a^2+b
  | 3 => a^3+3*a*b+c
  | _ => a^4+6*a^2*b+3*b^2+4*a*c+d

theorem correct (v : Fin n → ℕ) (h : (List.ofFn v).Perm (p ++ List.replicate (n-p.length) 0))
    (hj : j ∈ Finset.range 5) : (momentA v j:ℤ) = moment n p j := by
  have eq (f : ℕ → ℤ) : stat v f = total n p f := by
    simpa [stat,total,List.map_ofFn,List.sum_ofFn,List.sum_replicate] using (h.map f).sum_eq
  have eb : base v = ((p.map Nat.factorial).prod:ℤ) := by
    have z := congrArg (Nat.cast (R := ℤ)) (h.map Nat.factorial).prod_eq
    simpa [base,List.map_ofFn,List.prod_ofFn,List.prod_replicate] using z
  replace hj := Finset.mem_range.mp hj
  interval_cases j <;> simp only [m0,m1,m2,m3,m4,eb,eq,moment,mul_one]

end Power

/-- Integer and rational code never inspects the arbitrarily chosen witness
for a setoid. It only sees the multiplicities of the nonempty fibres. -/
theorem powers_perm {a b : Label k n} (h : Setoid.ker a = Setoid.ker b) :
    (List.ofFn (powers a)).Perm (List.ofFn (powers b)) := by
  let π := Setoid.ker a
  have ha : Function.Injective (fun q : Quotient π => a q.out) := by
    intro i j he
    simpa only [Quotient.out_eq] using Quotient.sound (s := π) he
  have hb : Function.Injective (fun q : Quotient π => b q.out) := by
    intro i j he
    have he' : π i.out j.out := Setoid.le_def.mp h.ge he
    simpa only [Quotient.out_eq] using Quotient.sound he'
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair _ _ ha hb
  have he (t : Slot k) : σ (a t) = b t := by
    have h₀ : a (Quotient.mk π t).out = a t := Setoid.ker_def.mp (Quotient.mk_out t)
    have h₁ : b (Quotient.mk π t).out = b t := Setoid.le_def.mp h.le (Quotient.mk_out t)
    simpa only [h₀,h₁] using hs (Quotient.mk π t)
  have eq : powers b ∘ σ = powers a := by
    funext i
    simp only [Function.comp_apply,powers,← he,σ.injective.eq_iff]
  rw [← eq]
  exact σ.ofFn_comp_perm _

structure Box where
  lo : ℚ
  hi : ℚ

noncomputable def Box.real (b : Box) : Enclosure := ⟨b.lo,b.hi⟩

def factorQ (n : ℕ) (p : Pattern) (j : ℕ) : ℚ :=
  (n:ℚ)^j * Power.moment n p j / n.ascFactorial (8+2*j)

def poly (n : ℕ) (c : ℕ → Box) (p : Pattern) : Box :=
  ⟨∑ j ∈ Finset.range 5, (c j).lo * factorQ n p j,
   ∑ j ∈ Finset.range 5, (c j).hi * factorQ n p j⟩

theorem poly_compatible (n : ℕ) (c : ℕ → Box) :
    Compatible n (blockEndpoints n (Finset.range 5) (fun j => (c j).real))
      (fun p => (poly n c p).real) := by
  intro a p _ _ hp
  have ht : ∃ b : Label 4 n, Setoid.ker b = Setoid.ker a := ⟨a,rfl⟩
  have he := (powers_perm ht.choose_spec).trans hp
  have eq (j : ℕ) (hj : j ∈ Finset.range 5) : factor ht.choose j = (factorQ n p j:ℝ) := by
    have hu := congrArg (Int.cast (R := ℝ)) (Power.correct _ he hj)
    push_cast at hu
    unfold factor factorQ
    push_cast
    rw [hu]
  rw [blockEndpoints,dite_eq_left ht]
  simp only [polyEndpoints,poly,Box.real]
  push_cast
  congr 1 <;> exact Finset.sum_congr rfl (fun j hj => by rw [eq j hj])

/-- Enclosures generated from the checked weighted hat samples. -/
def hats (s : Five Witness) (j : ℕ) : Box :=
  let c := (solve (values s)).get j
  ⟨c-695*24*unit,c+695*24*unit⟩

theorem quartic_compatible (n : ℕ) (s : Five Witness) :
    Compatible n (blockEndpoints n (Finset.range 5) (bounds s))
      (fun p => (poly n (hats s) p).real) := poly_compatible n (hats s)

end SphericalCovering.ChartMiddle.Cost
