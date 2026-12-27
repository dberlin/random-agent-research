module

public import NOFBNS

@[expose] public section
noncomputable section
open Finset Classical
open scoped ComplexConjugate
namespace NOF
variable {q r k : ℕ} [Fact q.Prime]
abbrev Vec (q r : ℕ) := Fin r → ZMod q

def gip (z : Board k (Vec q r)) := ∑ i, ∏ j, z j i

def tensor (w : Vec q r) (z : Board k (Vec q r)) := ∑ i, w i * ∏ j, z j i

def corr (w : Vec q r) (C : Board k (Vec q r) → ℝ) :=
  (Law.uniform _).Z fun z => (C z : ℂ) * ZMod.stdAddChar (tensor w z)

def bad (n : ℕ) (w : Vec q r) := ∏ i, if w i = 0 then (1:ℝ) else n / (q : ℝ)

theorem bad_nn (n : ℕ) (w : Vec q r) : 0 ≤ bad n w :=
  prod_nonneg fun _ _ => by split <;> positivity

theorem vector_mean (f : Fin r → ZMod q → ℝ) :
    (Law.uniform (Vec q r)).E (fun a => ∏ i, f i (a i)) =
    ∏ i, (Law.uniform (ZMod q)).E (f i) := by
  simp only [Law.uniform, Law.E, ← mul_sum, prod_mul_distrib, Fintype.prod_sum,
    prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, inv_pow]

theorem bad_step (n : ℕ) (w a : Vec q r) :
    (Law.uniform (Vec q r)).E (fun b => bad n (fun i => w i * (a i - b i))) ≤ bad (n+1) w := by
  unfold bad
  rw [vector_mean (fun i b => if w i * (a i - b) = 0 then 1 else n / (q : ℝ))]
  apply prod_le_prod₀
  · exact fun _ _ => sum_nonneg fun _ _ => mul_nonneg ((Law.uniform _).pos _) (by dsimp; split <;> positivity)
  intro i _
  by_cases hw : w i = 0
  · simp [hw]
  have hq : (0:ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  calc
    _ ≤ (Law.uniform (ZMod q)).E (fun b => (if a i = b then 1 else 0) + n / (q : ℝ)) := by
      apply Law.mono; intro b
      simp only [mul_eq_zero, hw, false_or, sub_eq_zero]
      split <;> simp
      positivity
    _ = _ := by
      rw [Law.add, Law.const]
      simp [Law.E,Law.uniform,ZMod.card,hw,mul_ite]
      ring

omit [Fact q.Prime] in
theorem char_sum {N : ℕ} (χ : AddChar (ZMod N) ℂ) (s : Finset (Fin r)) (f : Fin r → ZMod N) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem corr_one (w : Vec q r) {C : Board 1 (Vec q r) → ℝ} (h : Cylinder C) :
    ‖corr w C‖ ≤ bad 0 w := by
  let o : Board 1 (Vec q r) := 0
  have hc (z) : C z = C o := by
    obtain ⟨φ,hφ,e⟩ := h
    have eq : (∀ j, φ j z) ↔ ∀ j, φ j o := by
      constructor <;> intro hi j <;> exact hφ _ _ _ (fun i hij => (hij (Subsingleton.elim _ _)).elim) (hi j)
    rw [e,e]; by_cases ht : ∀ j, φ j z
    · simp [ht,eq.mp ht]
    · simp [ht,mt eq.mpr ht]
  let e : Vec q r ≃ Board 1 (Vec q r) := (Equiv.funUnique (Fin 1) (Vec q r)).symm
  have ev (a : Vec q r) : tensor w (e a) = ∑ i, a i * w i := by
    simp [tensor,e,mul_comm]
  unfold corr
  rw [Law.Z_reindex e]
  simp_rw [hc,ev,char_sum]
  rw [Law.Z_scale]
  by_cases hz : ∀ i, w i = 0
  · simp [hz,bad]
    rcases h.binary o with h|h <;> simp [h, Law.Z, ← Complex.ofReal_sum, (Law.uniform (Vec q r)).total]
  · obtain ⟨i,hi⟩ := not_forall.mp hz
    have he : (∑ a : Vec q r, ∏ i, ZMod.stdAddChar (a i * w i)) = 0 := by
      rw [← Fintype.prod_sum (fun (i : Fin r) (a : ZMod q) => ZMod.stdAddChar (a * w i))]
      exact prod_eq_zero (mem_univ i) (by rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]; simp [hi])
    simp only [Law.Z, Law.uniform, ← mul_sum, he, mul_zero, norm_zero]
    exact bad_nn _ _

theorem tensor_diff (w a b : Vec q r) (z : Board k (Vec q r)) :
    tensor w (Fin.cons a z) - tensor w (Fin.cons b z) =
      tensor (fun i => w i * (a i - b i)) z := by
  simp only [tensor, ← sum_sub_distrib, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  apply sum_congr rfl; intro i _; ring

theorem corr_bound (n : ℕ) (w : Vec q r) {C : Board (n+1) (Vec q r) → ℝ} (h : Cylinder C) :
    ‖corr w C‖ ^ (2^n : ℕ) ≤ bad n w := by
  induction n generalizing w with
  | zero => simpa using corr_one w h
  | succ n ih =>
    obtain ⟨u,D,hu,hd,he⟩ := h.peel
    let d := Law.uniform (Vec q r)
    let e := Law.uniform (Board (n+1) (Vec q r))
    let F := fun (a : Vec q r) (z : Board (n+1) (Vec q r)) =>
      (D a z : ℂ) * ZMod.stdAddChar (tensor w (Fin.cons a z))
    have eq : corr w C = e.Z (fun z => u z * d.Z fun a => F a z) := by
      unfold corr
      rw [Law.Z_reindex (Fin.consEquiv (fun _ : Fin (n+2) => Vec q r)), Law.Z_pair, Law.Z_comm]
      congr 1; funext z
      rw [← Law.Z_scale]
      congr 1; funext a
      change (C (Fin.cons a z) : ℂ) * _ = _
      rw [he,Complex.ofReal_mul,mul_assoc]; rfl
    rw [eq]
    apply (d.eliminate e u hu F n).trans
    apply d.upper; intro a
    apply le_trans _ (bad_step n w a)
    apply d.mono; intro b
    have eq' : e.Z (fun z => F a z * conj (F b z)) =
        corr (fun i => w i * (a i - b i)) (fun z => D a z * D b z) := by
      unfold corr
      congr 1; funext z
      rw [← tensor_diff, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      simp only [F,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]; ring
    rw [eq']
    exact ih _ ((hd a).mul (hd b))

theorem plain_bound (n : ℕ) (w : Vec q r) :
    ‖corr w (fun _ : Board (n+1) (Vec q r) => 1)‖ ≤ bad n w := by
  induction n generalizing w with
  | zero => exact corr_one _ cylinder_one
  | succ n ih =>
    unfold corr
    rw [Law.Z_reindex (Fin.consEquiv (fun _ : Fin (n+2) => Vec q r)), Law.Z_pair]
    apply (Law.Z_le _ _).trans
    have he : bad (n+1) w = bad (n+1) (-w) := by simp [bad]
    rw [he]
    apply le_trans _ (bad_step n (-w) 0)
    apply Law.mono; intro a
    have H := ih (fun i => w i * a i)
    simp only [Pi.neg_apply,Pi.zero_apply,zero_sub,neg_mul_neg]
    convert H using 1
    unfold corr
    congr 2
    funext z
    change (1:ℂ) * ZMod.stdAddChar (tensor w (Fin.cons a z)) = _
    simp [tensor, Fin.prod_univ_succ, mul_assoc]

def weight {X Z : Type} [DecidableEq X] (g : Z → X) (q : ℕ) (x : X) (z : Z) : ℝ :=
  if g z = x then q else 0

def disc (q n r : ℕ) : ℝ := ((q:ℝ)-1) * ((n:ℝ)/q) ^ ((r:ℝ)/(2:ℝ)^n)

def eta (q n r : ℕ) : ℝ := ((q:ℝ)-1) * ((n:ℝ)/q) ^ r

theorem fourier (x y : ZMod q) :
    ((if y = x then (q:ℂ) else 0) - 1) =
      ∑ a ∈ univ.erase (0 : ZMod q), ZMod.stdAddChar (a * (y-x)) := by
  rw [sum_erase_eq_sub (mem_univ _), AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [ZMod.card,sub_eq_zero]

theorem fourier_bound (C : Board k (Vec q r) → ℝ) (x : ZMod q) (b : ℝ)
    (h : ∀ a : ZMod q, a ≠ 0 → ‖corr (fun _ => a) C‖ ≤ b) :
    let d := Law.uniform (Board k (Vec q r))
    |d.E (fun z => weight gip q x z * C z) - d.E C| ≤ ((q:ℝ)-1)*b := by
  let d := Law.uniform (Board k (Vec q r))
  let S := univ.erase (0 : ZMod q)
  have he : ((d.E (fun z => weight gip q x z * C z) - d.E C : ℝ) : ℂ) =
      ∑ a ∈ S, ZMod.stdAddChar (a * -x) * corr (fun _ => a) C := by
    rw [← Law.sub, ← Law.real_Z]
    have hs (z : Board k (Vec q r)) :
        ((weight gip q x z * C z - C z : ℝ) : ℂ) =
          ∑ a ∈ S, ZMod.stdAddChar (a * -x) *
            ((C z : ℂ) * ZMod.stdAddChar (tensor (fun _ => a) z)) := by
      have hw : (weight gip q x z : ℂ) = if gip z = x then (q:ℂ) else 0 := by
        simp [weight, apply_ite Complex.ofReal]
      rw [Complex.ofReal_sub,Complex.ofReal_mul,hw,← sub_one_mul,fourier, sum_mul]
      apply sum_congr rfl; intro a _
      have eq : tensor (fun _ => a) z = a * gip z := by rw [tensor,gip,mul_sum]
      rw [eq,sub_eq_add_neg,mul_add,AddChar.map_add_eq_mul]; ring
    simp_rw [hs]
    simp only [Law.Z, corr, d, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm]
  have hq : 1 ≤ q := (Fact.out : q.Prime).pos
  change |d.E _ - d.E C| ≤ _
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ S, b := sum_le_sum fun a ha => by
      rw [norm_mul,AddChar.norm_apply,one_mul]
      exact h a (mem_erase.mp ha).1
    _ = _ := by simp [S,card_erase_of_mem,ZMod.card,Nat.cast_sub hq]

theorem gip_marginal (n : ℕ) (x : ZMod q) :
    |(Law.uniform (Board (n+1) (Vec q r))).E (weight gip q x) - 1| ≤ eta q n r := by
  have h := fourier_bound (fun _ : Board (n+1) (Vec q r) => 1) x (((n:ℝ)/q)^r)
    (fun a ha => by simpa [bad,ha,div_pow] using plain_bound n (fun _ : Fin r => a))
  simpa [eta] using h

theorem gip_discrepancy (n : ℕ) {C : Board (n+1) (Vec q r) → ℝ}
    (h : Cylinder C) (x : ZMod q) :
    let d := Law.uniform (Board (n+1) (Vec q r))
    |d.E (fun z => weight gip q x z * C z) - d.E C| ≤ disc q n r := by
  apply fourier_bound
  intro a ha
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^n ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ (n:ℝ)/q)]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0), Real.rpow_natCast]
  simpa [bad,ha,div_pow] using corr_bound n (fun _ : Fin r => a) h

end NOF
