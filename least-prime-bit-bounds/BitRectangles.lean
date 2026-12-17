module
public import PrimeMoment
public import AdaptiveScale
public import LiftedDigits

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.SieveModel
open LeastPrimeBitBounds Finset GrowingBudget GrowingBudget.FreqModel Real AdaptiveDivisorBounds
open scoped Classical

/-- Cauchy--Schwarz twice, with arbitrary signs on the rectangle. -/
theorem signed_fourth {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → ℝ)
    (U : Finset X) (V : Finset Y) :
    (∑ x ∈ U, ∑ y ∈ V, M x y)^4 ≤ ((U.card:ℝ)*V.card)^2 * trace4 M := by
  have e : (∑ p ∈ U ×ˢ U, gram M p) = ∑ y, (∑ x ∈ U, M x y)^2 := by
    unfold gram
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sq,sum_product,sum_mul]
    exact sum_congr rfl fun x _ => (mul_sum U (fun i => M i y) (M x y)).symm
  have cs (S : Finset Y) (f : Y → ℝ) : (∑ y ∈ S, f y)^2 ≤ S.card * ∑ y, f y ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have g := sum_mul_sq_le_sq_mul_sq (U ×ˢ U) (fun _ => (1:ℝ)) (gram M)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul] at g
  have hg : (∑ p ∈ U ×ˢ U, gram M p)^2 ≤ (U.card:ℝ)^2 * trace4 M := by
    rw [sq (U.card:ℝ)]
    exact g.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) (by positivity))
  rw [sum_comm,show 4 = 2*2 by decide,pow_mul,mul_comm (U.card:ℝ),mul_pow,mul_assoc]
  rw [e] at hg
  exact (pow_le_pow_left₀ (sq_nonneg _) (cs V (fun y => ∑ x ∈ U, M x y)) 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hg (by positivity))

variable {m k h : ℕ} {A B : Finset (Fin m)}

def Feet (k : ℕ) (A B : Finset (Fin m)) : Prop := Disjoint A B ∧
  s0 m k ≤ A.card ∧ A.card ≤ B.card ∧ B.card ≤ 4*A.card ∧ (B.card:ℝ) ≤ 2*m*(q k)^2

def raw (F : ℕ → ℝ) (A B : Finset (Fin m)) (x : ℕ) :=
  trace4 (fun u v => F (x + (bitSum A u + bitSum B v)))

def atSpine (F : ℕ → ℝ) (A B : Finset (Fin m)) (z : Input m) :=
  trace4 (fun u v => F (value (box A B z u v)))

def lossRate (m k : ℕ) := exp (-(s0 m k * log 2 / 64))

def threshold (a b : ℕ) := exp ((2*((a:ℝ)+b) - a/8)*log 2)

def deficit (F : ℕ → ℝ) (k : ℕ) (x : Input m) :=
  ∃ A B : Finset (Fin m), Feet k A B ∧ threshold A.card B.card < atSpine F A B x

def exceptional (F : ℕ → ℝ) (m k : ℕ) := univ.filter (deficit (m:=m) F k)

def region (A B : Finset (Fin m)) (z : Input m) (U : Finset (Bits A)) (V : Finset (Bits B)) :=
  (U ×ˢ V).image (fun p => box A B z p.1 p.2)

lemma region_bound {F : ℕ → ℝ} (hf : Feet k A B) (z : Input m)
    (U : Finset (Bits A)) (V : Finset (Bits B)) (hu : side A.card ≤ U.card) (hv : side B.card ≤ V.card)
    (good : ∃ x ∈ region A B z U V, x ∉ exceptional F m k) :
    (∑ x ∈ region A B z U V, F (value x)) ≤ (region A B z U V).card * lossRate m k := by
  obtain ⟨x,hx,hgood⟩ := good
  obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hx
  have hb : atSpine F A B z ≤ threshold A.card B.card := by
    by_contra! ht
    apply hgood
    refine mem_filter.mpr ⟨mem_univ _,A,B,hf,?_⟩
    have e (i : Bits A) (j : Bits B) : box A B (box A B z u v) i j = box A B z i j := by
      funext r; by_cases ha : r ∈ A <;> by_cases hb : r ∈ B <;> simp [box,ha,hb]
    simpa only [atSpine,e] using ht
  have hi : Function.Injective (fun p : Bits A × Bits B => box A B z p.1 p.2) := by
    intro p r he
    apply Prod.ext
    · funext i; simpa [box] using congrFun he i.val
    · funext i
      have h : i.val ∉ A := disjoint_left.mp hf.1.symm i.property
      simpa [box,h] using congrFun he i.val
  rw [region,sum_image hi.injOn,sum_product,card_image_of_injective _ hi,card_product,Nat.cast_mul]
  have hn : 0 ≤ (U.card:ℝ)*V.card := by positivity
  have hs : threshold A.card B.card ≤ ((U.card:ℝ)*V.card)^2 * lossRate m k ^ 4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold side; positivity)
      (mul_le_mul hu hv (exp_pos _).le (by positivity)) 2) (by positivity))
    unfold threshold side lossRate
    rw [← exp_add,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
    have ht : (B.card:ℝ) ≤ 4*A.card := by exact_mod_cast hf.2.2.2.1
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ log 2 by positivity),
      mul_le_mul_of_nonneg_right hf.2.1 (show 0 ≤ log 2 by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) (by positivity : 0 ≤ log 2)]
  have d := signed_fourth (fun i j => F (value (box A B z i j))) U V
  have e := d.trans (mul_le_mul_of_nonneg_left (hb.trans hs) (sq_nonneg _))
  by_contra! contra
  exact (pow_lt_pow_left₀ contra (by unfold lossRate; positivity) (by decide : 4 ≠ 0)).not_ge
    (e.trans_eq (by ring))

/-- Forgetting the free bits incurs at most their full cardinality. No
Fourier estimate on a distribution conditioned by adaptive choices is used. -/
theorem full_to_spine (F : ℕ → ℝ) (hd : Disjoint A B) (h : ℕ) :
    (∑ z : Input m, atSpine F A B z ^ h) ≤
      (2:ℝ)^(A.card+B.card) * ∑ x ∈ range (2*2^m), raw F A B x ^ h := by
  let base := fun z : Input m => 2^m + outside (A ∪ B)ᶜ z
  let code := fun z : Input m => (base z, (fun i : ↥A => z i.val), (fun j : ↥B => z j.val))
  have de (z) : value z = (code z).1 + bitSum A (code z).2.1 + bitSum B (code z).2.2 := by
    have e : box A B z (code z).2.1 (code z).2.2 = z := by
      funext i; unfold box; split <;> simp [code]
    conv_lhs => rw [← e,value_box hd]
  have hi : Function.Injective code := by
    intro x y he
    have e : value x = value y := by rw [de x,de y,he]
    exact (digits m).symm.injective (Fin.ext (Nat.add_left_cancel e))
  let S := range (2*2^m) ×ˢ (univ : Finset (Bits A × Bits B))
  have sub : univ.image code ⊆ S := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_univ _⟩
    have e := de z
    unfold value at e
    have := ((digits m).symm z).isLt
    omega
  have eq (z) : atSpine F A B z = raw F A B (code z).1 := by
    simp only [atSpine,raw,value_box hd,add_assoc,code,base]
  calc
    _ = ∑ p ∈ univ.image code, raw F A B p.1 ^ h := by rw [sum_image hi.injOn]; simp_rw [eq]
    _ ≤ ∑ p ∈ S, raw F A B p.1 ^ h := sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
      pow_nonneg (trace4_nonneg _) _
    _ = _ := by simp [S,sum_product,Bits,pow_add,mul_sum]

/-- Fourth trace moment before the exceptional-set argument. -/
def TraceEstimate (m k h : ℕ) (F : ℕ → ℝ) :=
  ∀ A B : Finset (Fin m), Feet k A B →
    (∑ z : Input m, atSpine F A B z ^ h) ≤
      2^m * exp ((2*((A.card:ℝ)+B.card) - A.card/2)*h*log 2)

lemma exceptions {F : ℕ → ℝ} (hmom : TraceEstimate m k h F)
    (hh : 256 ≤ h) (hs : 2 * exp (-(h:ℝ)/64) ≤ unitRate k / 2) :
    ((exceptional F m k).card:ℝ) ≤ 2^m * exp (-s0 m k) := by
  let P := (univ : Finset (Finset (Fin m) × Finset (Fin m))).filter (fun p => Feet k p.1 p.2)
  let bad := fun p : Finset (Fin m) × Finset (Fin m) =>
    univ.filter fun z => threshold p.1.card p.2.card < atSpine F p.1 p.2 z
  let u := exp (-(h:ℝ)/64)
  let C := (2:ℝ)^m * exp (-(2*s0 m k))
  have hc : 0 ≤ C := by unfold C; positivity
  have fixed (p) (hp : p ∈ P) : ((bad p).card:ℝ) ≤ C * u^(p.1.card+p.2.card) := by
    obtain ⟨A,B⟩ := p
    have ha : Feet k A B := (mem_filter.mp hp).2
    have ht : 0 < threshold A.card B.card := exp_pos _
    apply le_of_mul_le_mul_right _ (pow_pos ht h)
    calc
      _ = ∑ _z ∈ bad (A,B), threshold A.card B.card ^ h := by simp
      _ ≤ ∑ z ∈ bad (A,B), atSpine F A B z ^ h := sum_le_sum fun _ hz =>
        pow_le_pow_left₀ ht.le (mem_filter.mp hz).2.le _
      _ ≤ ∑ z, atSpine F A B z ^ h := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        pow_nonneg (trace4_nonneg _) _
      _ ≤ _ := by
        refine (hmom A B ha).trans ?_
        unfold C u threshold
        simp only [← exp_nat_mul,mul_assoc,← exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [exp_le_exp]
        have hba : (B.card:ℝ) ≤ 4*A.card := by exact_mod_cast ha.2.2.2.1
        have hha : (256:ℝ) ≤ h := by exact_mod_cast hh
        push_cast
        nlinarith only [ha.2.1,mul_le_mul_of_nonneg_right hha (Nat.cast_nonneg (α:=ℝ) A.card),
          mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg (α:=ℝ) h),
          mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ (h:ℝ)*A.card by positivity),
          Nat.cast_nonneg (α:=ℝ) A.card]
  have sub : exceptional F m k ⊆ P.biUnion bad := by
    intro x hx
    obtain ⟨A,B,ha,hb⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨(A,B),mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  have hu : 0 < u := exp_pos _
  calc
    _ ≤ ∑ p ∈ P, ((bad p).card:ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ p ∈ P, C * u^(p.1.card+p.2.card) := sum_le_sum fixed
    _ ≤ ∑ p : Finset (Fin m) × Finset (Fin m), C * u^(p.1.card+p.2.card) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = C * ((1+u)^m)^2 := by rw [← mul_sum,Scale.powerset_weight]
    _ ≤ C * ((exp u)^m)^2 := by have : 1+u ≤ exp u := by linarith [add_one_le_exp u]
                                gcongr
    _ ≤ _ := by
      unfold C
      rw [← exp_nat_mul,← exp_nat_mul,mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      unfold u s0; push_cast
      linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) m)]

#print axioms region_bound
#print axioms exceptions
end LeastPrimeBitBounds.SieveModel
