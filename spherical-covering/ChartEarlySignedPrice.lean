module

public import ChartEarlySignedRouting
public import ChartEarlySigned

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Routing
open ChartGaussian ChartGaussian.Envelope ChartGaussian.Inversion ChartGaussian.TestData
open ChartMiddle.Cost ChartMiddle.Cost.Compress Finset
open scoped Classical

variable {k : ℕ} {t : Table k}

def ceiling (x y : Box) := max (max (x.lo*y.lo) (x.hi*y.lo)) (max (x.lo*y.hi) (x.hi*y.hi))
def total (t : Table k) (G : Terms → Box) (J : Row k → Box) :=
  (t.map fun a => (a.2.1:ℚ)*max 0 (ceiling (G a.2.2) (J a.1))).sum / 2^k

def negative (x : Box) : Box := ⟨-x.hi,-x.lo⟩
def quotient (x y : Box) : Box :=
  ⟨min (x.lo/y.lo) (x.lo/y.hi),max (x.hi/y.lo) (x.hi/y.hi)⟩

def cPrice (c : Row 3 → Box) := total t3 (fun t => negative (signed Window.cubic t)) c

def qPrice (Z : Pattern → Box) (den : Box) (q : Row 4 → Box) :=
  total t4 (fun t => quotient (signed (Raised.mixed Z) t) den) q

noncomputable section

private lemma group (v : Allocation t) (I : Setoid (Slot k) → Enclosure) (G : Terms → Box)
    (h : ∀ τ i, v.tags τ = some i → I τ = (G t[i].2.2).real) (i : Fin t.length) :
    (table v).group I i =
      ⟨count v.tags i*(G t[i].2.2).real.lo,count v.tags i*(G t[i].2.2).real.hi⟩ := by
  have eq (f : Enclosure → ℝ) :
      (∑ τ with v.tags τ = some i, f (I τ)) = count v.tags i * f (G t[i].2.2).real := by
    refine (sum_congr rfl (g := fun _ => f (G t[i].2.2).real) ?_).trans ?_
    · intro τ hτ; rw [h τ i (mem_filter.mp hτ).2]
    · rw [sum_const,nsmul_eq_mul]; rfl
  exact congrArg₂ Enclosure.mk (eq Enclosure.lo) (eq Enclosure.hi)

private lemma ceiling_le (x y : Box) (m n : ℕ) (hm : m ≤ n) :
    Direct.Table.ceiling ⟨(m:ℝ)*x.real.lo,(m:ℝ)*x.real.hi⟩ y.real ≤
      ((n:ℚ)*max 0 (ceiling x y):ℚ) := by
  have hn : (m:ℝ) ≤ n := by exact_mod_cast hm
  rw [Rat.cast_mul,Rat.cast_natCast,Rat.cast_max,Rat.cast_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (le_max_left _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
  apply le_of_eq
  simp only [ceiling,Direct.Table.ceiling,endpoint,Box.real,Rat.cast_max,Rat.cast_mul,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg m),mul_assoc]

private lemma upper (v : Allocation t) (I : Setoid (Slot k) → Enclosure) (G : Terms → Box)
    (J : Row k → Box) (h : ∀ τ i, v.tags τ = some i → I τ = (G t[i].2.2).real) :
    (table v).bound I (fun r => (J r).real) ≤ (total t G J:ℝ) := by
  unfold Direct.Table.bound total
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_rhs => rw [← List.ofFn_get t,List.map_ofFn,List.sum_ofFn]
  rw [Rat.cast_sum]
  change (∑ i : Fin t.length, Direct.Table.ceiling ((table v).group I i) (J t[i].1).real) ≤ _
  refine sum_le_sum fun i _ => ?_
  rw [group v I G h]
  exact ceiling_le _ _ _ _ (v.budget i)

lemma cubic_bound (c : Row 3 → Box) :
    (table cubic).bound (fun τ => Direct.Table.negative
      (Envelope.coefficient (ChartMiddle.Cost.select 41 Window.cubic) τ))
      (fun r => (c r).real) ≤ (cPrice c:ℝ) := by
  apply upper cubic _ (fun t => negative (signed Window.cubic t))
  intro τ i hi
  have ht : terms t3[i].1 = t3[i].2.2 :=
    of_decide_eq_true (List.all_eq_true.mp check3 t3[i] (List.getElem_mem _))
  rw [coeff_eq (cubic.matchRow _ _ hi) (select_compatible 41 Window.cubic) (by decide),ht,← signed_real]
  simp [Direct.Table.negative,negative,Box.real]

lemma quartic_bound (Z : Pattern → Box) (den : Box) (q : Row 4 → Box) :
    (table quartic).bound (Raised.fourth Z den) (fun r => (q r).real) ≤ (qPrice Z den q:ℝ) := by
  apply upper quartic _ (fun t => quotient (signed (Raised.mixed Z) t) den)
  intro τ i hi
  have ht : terms t4[i].1 = t4[i].2.2 :=
    of_decide_eq_true (List.all_eq_true.mp check4 t4[i] (List.getElem_mem _))
  rw [Raised.fourth,coeff_eq (quartic.matchRow _ _ hi) (Raised.compatible Z) (by decide),ht,← signed_real]
  simp [Raised.quotient,quotient,Box.real]

end
end SphericalCovering.ChartEarly.Signed.Routing
