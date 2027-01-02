module

public import ExteriorConeMomentPack
import all ExteriorConeSeedWeights
import all ExteriorC16Coefficients

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Moment
open Ops Finset Laurent Laurent.Z Cone.Seed

/-- The generator stores each nonempty source row as little-endian
offset-binary lanes. Source equality is verified after decoding. -/
def unpack : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, v => if v = 0 then [] else
      (((v % 2^129:ℕ):ℤ) - 2^128) :: unpack n (v >>> 129)

def rows (words : List ℕ) : Rows := words.map (unpack 36)

/-- Bind the witness to every signed source lane, not just its positive
quadrant. The two size tests justify the zero padding below. -/
def check (r : Rows) (s : Sample) : Bool :=
  decide (r.length ≤ 72) && r.all (fun row => decide (row.length ≤ 36)) &&
    decide (((Seed.series r : Laurent 80 319) - s.plane 80 319).data.charge = 0)

/-- Exact signed residual in the original 100-bit units, including the tail. -/
def residual (r : Rows) (k i : ℕ) : ℤ := original r k i - 2^56 * quant r k i

def mass (n m order : ℕ) (c : ℕ → ℕ → ℤ) :=
  C16.total (fun k => weight order k * C16.total (fun i => (c k i).natAbs) m) n

def approx (r : Rows) : Moment where
  data := pack r
  norm order := (mass 36 16 order (quant r):ℚ) / 2^44
  error order := (mass 72 36 order (residual r):ℚ) / 2^100

/-- A single enormous hex literal is quadratic to parse. Keep the checked
integer identical, assembling fixed 4096-bit chunks from low to high. -/
def join : List ℕ → ℕ
  | [] => 0
  | h :: t => h + (join t <<< 4096)

/-- A generated cache stores exact integer numerators, not rounded bounds.
`same` checks all three orders as well as the word and its structural budget. -/
structure Cache where
  word : ℤ
  n₀ : ℕ
  n₁ : ℕ
  n₂ : ℕ
  e₀ : ℕ
  e₁ : ℕ
  e₂ : ℕ

def Cache.value (c : Cache) : Moment where
  data := ⟨31, 36, 2*c.n₀, c.word⟩
  norm order := ((match order with | 0 => c.n₀ | 1 => c.n₁ | _+2 => c.n₂):ℕ) / (2^44:ℚ)
  error order := ((match order with | 0 => c.e₀ | 1 => c.e₁ | _+2 => c.e₂):ℕ) / (2^100:ℚ)

def Cache.same (c : Cache) (r : Rows) : Bool :=
  decide ((pack r).cols = 31 ∧ (pack r).rows = 36 ∧ (pack r).budget = 2*c.n₀ ∧
    (pack r).word = c.word ∧
    mass 36 16 0 (quant r) = c.n₀ ∧ mass 36 16 1 (quant r) = c.n₁ ∧ mass 36 16 2 (quant r) = c.n₂ ∧
    mass 72 36 0 (residual r) = c.e₀ ∧ mass 72 36 1 (residual r) = c.e₁ ∧
    mass 72 36 2 (residual r) = c.e₂)

theorem Cache.eq {c : Cache} {r : Rows} (h : c.same r = true) : c.value = approx r := by
  obtain ⟨h₁,h₂,h₃,h₄,n₀,n₁,n₂,e₀,e₁,e₂⟩ := of_decide_eq_true h
  have hd : (c.value).data = pack r := by
    change (⟨31,36,2*c.n₀,c.word⟩ : Data 53 223) = _
    rw [← h₁, ← h₂, ← h₃, ← h₄]
  have hn : c.value.norm = (approx r).norm := by
    funext order
    match order with
    | 0 => rw [Cache.value, approx]; dsimp only; rw [n₀]
    | 1 => rw [Cache.value, approx]; dsimp only; rw [n₁]
    | k+2 =>
      have hh : mass 36 16 (k+2) (quant r) = c.n₂ := n₂
      rw [Cache.value, approx]; dsimp only; rw [hh]
  have he : c.value.error = (approx r).error := by
    funext order
    match order with
    | 0 => rw [Cache.value, approx]; dsimp only; rw [e₀]
    | 1 => rw [Cache.value, approx]; dsimp only; rw [e₁]
    | k+2 =>
      have hh : mass 72 36 (k+2) (residual r) = c.e₂ := e₂
      rw [Cache.value, approx]; dsimp only; rw [hh]
  exact congr (congrArg₂ Moment.mk hd hn) he

noncomputable section
local notation "I" => Set.Icc (-2.25:ℝ) 3.25
variable {u : ℂ} {τ a x : ℝ} {r : Rows} {s : Sample} {f : ℝ → ℝ}

def coefficient (m bits : ℕ) (c : ℕ → ℕ → ℤ) (τ : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range m, (c k i:ℝ) * cheb (82*τ-1) i / 2^bits

private lemma bounded (n m bits order : ℕ) (c : ℕ → ℕ → ℤ) (ht : |82*τ-1| ≤ 1)
    (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) :
    |atOrder order a x (chebSum n (coefficient m bits c τ))| ≤
      ((mass n m order c:ℚ) / 2^bits:ℚ) := by
  let E := fun k => ∑ i ∈ range m, |(c k i:ℝ)| / 2^bits
  have hc (k : ℕ) (_ : k < n) : |coefficient m bits c τ k| ≤ E k := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^bits)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound ht _)) (by positivity)
  refine (atOrder_chebSum_le order ha hx hne hc).trans_eq ?_
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
  simp only [mass, C16.total_eq, Nat.cast_sum, Nat.cast_mul, E, sum_div, mul_sum,
    mul_div_assoc, Nat.cast_natAbs, Int.cast_abs]

private lemma original_coeff (r : Rows) (τ : ℝ) (k : ℕ) (h : (r[k]?.getD []).length ≤ 36) :
    coefficient 36 100 (original r) τ k = (Weight.copies k:ℝ) * Seed.coeff τ (r[k]?.getD []) := by
  unfold coefficient Seed.coeff
  rw [mul_sum]
  symm
  refine (sum_congr rfl (g := fun i => (original r k i:ℝ) * cheb (82*τ-1) i / 2^100)
    (fun i _ => ?_)).trans (sum_subset (range_mono h) ?_)
  · simp only [original, Int.cast_mul, Int.cast_natCast, mul_assoc, mul_div_assoc]
  · intro i _ hi
    simp [original, List.getElem?_eq_none (le_of_not_gt (mt mem_range.mpr hi))]

private lemma source_eq (h : check r s = true) (τ : ℝ) :
    Seed.value r τ = chebSum 72 (coefficient 36 100 (original r) τ) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hrow (k : ℕ) : (r[k]?.getD []).length ≤ 36 := by
    cases hk : r[k]? with
    | none => exact Nat.zero_le _
    | some t => exact h.1.2 t (List.mem_of_getElem? hk)
  funext z
  rw [Seed.value_eq, Backward.series, chebSum]
  have hlen := h.1.1
  rw [← sum_subset (range_mono (show r.length-1+1 ≤ 72 by omega))
    (f := fun k => coefficient 36 100 (original r) τ k * cheb ((z-0.5)/2.75) k) (by
      intro k _ hk
      have := mt mem_range.mpr hk
      rw [original_coeff r τ k (hrow k), List.getElem?_eq_none (by omega : r.length ≤ k)]
      simp [Seed.coeff]), sum_range_succ', add_comm]
  simp only [Seed.ordinary, original_coeff r τ _ (hrow _), Hermite.mode_eq, cheb, mul_one]

private lemma packed_eq (r : Rows) (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) :
    (fun z => chebSum 36 (fun k =>
      ((∑ j ∈ range 53, (((packedPlane r).coeff k).coeff j:ℂ)*u^j)/u^15).re) z / 2^45) =
      chebSum 36 (coefficient 16 44 (quant r) τ) := by
  funext z
  rw [chebSum, chebSum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  rw [packed_value r hu he k (mem_range.mp hk), coefficient, sum_mul, sum_div, sum_mul]
  exact sum_congr rfl fun i _ => by ring

private lemma residual_eq (r : Rows) (τ : ℝ) :
    (fun z => chebSum 72 (coefficient 36 100 (original r) τ) z -
      chebSum 36 (coefficient 16 44 (quant r) τ) z) =
      chebSum 72 (coefficient 36 100 (residual r) τ) := by
  funext z
  have hpad : chebSum 36 (coefficient 16 44 (quant r) τ) z =
      chebSum 72 (coefficient 36 44 (quant r) τ) z := by
    unfold chebSum
    refine (sum_congr rfl (g := fun k => coefficient 36 44 (quant r) τ k * cheb ((z-0.5)/2.75) k)
      (fun k _ => ?_)).trans (sum_subset (range_mono (by decide : 36 ≤ 72)) ?_)
    · congr 1
      exact sum_subset (range_mono (by decide : 16 ≤ 36)) fun i _ hi => by
        simp [quant, mt mem_range.mpr hi]
    · intro k _ hk
      simp [coefficient, quant, mt mem_range.mpr hk]
  rw [hpad, chebSum, chebSum, chebSum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sub_mul, coefficient, coefficient, coefficient, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [residual, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

private lemma atOrder_eq (order : ℕ) (h : hermite a x f = hermite a x (Seed.value r τ)) :
    atOrder order a x f = atOrder order a x (Seed.value r τ) := by
  match order with
  | 0 => simpa only [atOrder, Hermite.value_hermite] using congrArg (Hermite.value a x) h
  | 1 => simpa only [atOrder, Hermite.first_hermite] using congrArg (Hermite.first a x) h
  | _+2 => exact congrArg Hermite.d h

theorem correct (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ))
    (h : check r s = true) (hf : Rep u (s.plane 80 319) f) : (approx r).Correct u f := by
  have ht : |82*τ-1| ≤ 1 := by
    have h' := norm_add_le u u⁻¹
    rw [he, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      norm_inv, hu, inv_one] at h'
    linarith
  refine ⟨packedPlane r, pack_models r, pack_box r, ?_⟩
  rw [packed_eq r hu he]
  dsimp only
  intro order a x ha hx hne
  refine ⟨bounded 36 16 44 order (quant r) ht ha hx hne, ?_⟩
  have hzero : ((Seed.series r : Laurent 80 319) - s.plane 80 319).charge = 0 := by
    have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    rw [Laurent.charge, hz, Nat.cast_zero, zero_div]
  have hv := (scalarSeries hu he r).rep.hermite_eq hf hzero hu ha hx hne
  rw [atOrder_sub order hne (hf.differentiable a) (chebSum_differentiable _ _ a),
    atOrder_eq order hv.symm, source_eq h, ← atOrder_sub order hne
      (chebSum_differentiable _ _ a) (chebSum_differentiable _ _ a), residual_eq]
  exact bounded 72 36 100 order (residual r) ht ha hx hne

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.Moment
