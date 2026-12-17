import EndScale
open Finset SharedSummaries Real Filter
open scoped Classical
noncomputable section
namespace AlignedCells
variable {b N d B u : ℕ} {R W δ : ℝ}

private theorem layered (layers : List (Layer N)) (a r : Fin b → Fin N)
    (f : Fin b → Bit → Bit → Option Bit) (hb : 21 ≤ b) (hB : (1000:ℝ) ≤ B)
    (hbB : (b:ℝ) ≤ exp B) (hr : 0 < R) (hrb : R ≤ b) (hw : (b:ℝ) ≤ W)
    (Y : Input b → Prop) (v : Input b → Word N) (p : Chart Y v)
    (hu : B ≤ u) (hw' : W ≤ exp (2*u)) (hs : W ≤ p.S.card * u)
    (hev : p.S ⊆ univ.image evenPos) (hD : ∀ x, Y x → ((p.D x).card:ℝ) ≤ δ*p.S.card)
    (hd : 0 < δ) (hd' : 2 ≤ δ*u) (hd'' : 4*δ*(B:ℝ)^4*8^layers.length ≤ 1)
    (hR : (u:ℝ)^(8*32^layers.length) ≤ R) (hwires : ((layers.map Layer.wires).sum:ℝ) ≤ W)
    (win : ∀ x, Y x → event (fun y q =>
      let z := layers.foldl (fun w A => A.run w) (v y)
      Hit R (fun i => f i (z (a i)) (z (r i))) q) x) : density Y ≤ exp (-(u:ℝ)) := by
  induction layers generalizing Y v u δ with
  | nil =>
    have h : (u:ℝ)^8 ≤ R := by simpa using hR
    obtain ⟨e⟩ := end_scale hbB hB hu h hrb (by simpa using hd'')
    exact terminal p a r f e hb hr (by linarith [hB.trans (Nat.cast_le.mpr hu)]) hd (hw.trans hs) hev hD win
  | cons A l ih =>
    by_contra! rich
    have hx := hB.trans (Nat.cast_le.mpr hu)
    have up : 0 < (u:ℝ) := by linarith
    have wp : 0 < W := hr.trans_le (hrb.trans hw)
    obtain ⟨step⟩ := valid_step hx wp hw' hd'
    rw [List.map_cons,List.sum_cons,Nat.cast_add] at hwires
    obtain ⟨Z,sub,big,q,hq,nq,dq⟩ := peel p A step up hd wp
      ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hwires) hs hD rich
    have inc : u ≤ u^32 := Nat.le_self_pow (by decide) _
    have inc' : (u:ℝ) ≤ ((u^32:ℕ):ℝ) := by exact_mod_cast inc
    apply big.not_ge
    apply ih Z _ q (hu.trans inc) (hw'.trans (exp_le_exp.mpr (by linarith))) nq (hq.trans hev)
      dq (by positivity) _ _ _ ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hwires)
      (fun x hx => win x (sub x hx))
    · linarith only [hd',mul_le_mul_of_nonneg_left inc' hd.le]
    · rw [List.length_cons,pow_succ (8:ℝ)] at hd''; linarith only [hd'']
    · rw [Nat.cast_pow,← pow_mul]
      rw [List.length_cons,pow_succ] at hR
      rwa [show 32 * (8 * 32 ^ l.length) = 8 * (32 ^ l.length * 32) by ring]

/-- Finite resource form. B is a lower envelope for log b; the upper
    envelope on the scales is guaranteed by B^(64·32^d) ≤ R. -/
theorem finite_wire (C : Circuit b N) (hdepth : C.layers.length ≤ d) (hb : 21 ≤ b)
    (hB : (1000:ℝ) ≤ B) (hBd : (8:ℝ)^(d+1) ≤ B) (hbB : (b:ℝ) ≤ exp B)
    (hR : (B:ℝ)^(64*32^d) ≤ R) (hrb : R ≤ b) (hw : (C.wires:ℝ) ≤ b*(B:ℝ)^8) :
    C.probability R ≤ 72*(b:ℝ)^2 * exp (-((B:ℝ)^8)) := by
  let Y := event (fun x q => Hit R (C.predict x) q)
  let v := fun x : Input b => x ∘ C.input
  let S := (univ : Finset (Fin b)).image evenPos
  have inj : Function.Injective (evenPos (b:=b)) := by
    intro i j e; exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (congrArg Fin.val e))
  have cs : S.card = b := by unfold S; rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let p : Chart Y v := ⟨S,fun _ => ∅,C.input,fun _ _ _ => rfl,fun _ _ _ _ _ _ h => h⟩
  let u := B^8
  let W := (b:ℝ)*u
  have hu : B ≤ u := Nat.le_self_pow (by decide) _
  have bu : (B:ℝ) ≤ u := by exact_mod_cast hu
  have bp : (0:ℝ) < B := by linarith
  have up : 0 < (u:ℝ) := by linarith
  have hr := lt_of_lt_of_le (by positivity : 0 < (B:ℝ)^(64*32^d)) hR
  have sw : (b:ℝ) ≤ W := le_mul_of_one_le_right (by positivity) (by linarith)
  have wexp : W ≤ exp (2*u) := (times_exp hbB (exp_self _) up.le).trans (exp_le_exp.mpr (by linarith))
  have loss : 4*(2/(u:ℝ))*(B:ℝ)^4*8^C.layers.length ≤ 1 := by
    have hp : (8:ℝ)^C.layers.length ≤ 8^d := pow_le_pow_right₀ (by norm_num) hdepth
    rw [pow_succ] at hBd
    field_simp
    unfold u; push_cast
    linarith only [mul_le_mul_of_nonneg_left (show 8*(8:ℝ)^C.layers.length ≤ B by linarith)
      (by positivity : 0 ≤ (B:ℝ)^4),gap hB 5 8 (by decide),pow_pos bp 5]
  have rr : (u:ℝ)^(8*32^C.layers.length) ≤ R := by
    unfold u; rw [Nat.cast_pow,← pow_mul]
    apply le_trans _ hR
    apply pow_le_pow_right₀ (by linarith)
    rw [← mul_assoc]; exact Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by decide) hdepth)
  have h := layered C.layers C.left C.right C.decode hb hB hbB hr hrb sw Y v p hu wexp
    (by change W ≤ (S.card:ℝ)*u; rw [cs]) (Subset.refl _)
    (δ:=2/(u:ℝ)) (fun _ _ => by simp only [p,card_empty,Nat.cast_zero]; positivity)
    (by positivity) (by rw [div_mul_cancel₀ _ up.ne']) loss rr
    (by unfold W u; rw [Nat.cast_pow]; exact hw) (fun _ hx => hx)
  unfold u at h; rw [Nat.cast_pow] at h
  exact (promise_cost _ hb).trans (mul_le_mul_of_nonneg_left h (by positivity))

def exponent (d : ℕ) : ℝ := ((64*32^d : ℕ):ℝ)⁻¹

theorem exponent_pos (d : ℕ) : 0 < exponent d := by unfold exponent; positivity

private theorem real_scales (d k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ R : ℝ, (log b)^(2/exponent d) ≤ R → R ≤ b →
      0 < R ∧ ∃ B : ℕ, (1000:ℝ) ≤ B ∧ (8:ℝ)^(d+1) ≤ B ∧ (k:ℝ) ≤ B ∧ (b:ℝ) ≤ exp B ∧
        (B:ℝ)^(64*32^d) ≤ R ∧ R^exponent d ≤ (B:ℝ)+1 := by
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1001+8^(d+1)+(k:ℝ))),eventually_ge_atTop 21] with b hb hb'
  intro R hlo _
  change 1001+(8:ℝ)^(d+1)+(k:ℝ) ≤ log b at hb
  have hp : 0 < log b := by linarith [Nat.cast_nonneg (α:=ℝ) k,show (0:ℝ) < 8^(d+1) by positivity]
  have hr : 0 < R := lt_of_lt_of_le (by positivity) hlo
  have ha := exponent_pos d
  let B := ⌊R^exponent d⌋₊
  have high : R^exponent d < (B:ℝ)+1 := Nat.lt_floor_add_one _
  have sq : (log b)^2 ≤ R^exponent d := by
    have h := Real.rpow_le_rpow (by positivity) hlo ha.le
    rwa [← Real.rpow_mul hp.le,div_mul_cancel₀ _ ha.ne',Real.rpow_two] at h
  have low : log b ≤ B := by nlinarith [Nat.cast_nonneg (α:=ℝ) k,show (0:ℝ) < 8^(d+1) by positivity]
  have hB := hb.trans low
  have h8 : (0:ℝ) < 8^(d+1) := by positivity
  have hk := Nat.cast_nonneg (α:=ℝ) k
  refine ⟨hr,B,by linarith,by linarith,by linarith,?_,?_,high.le⟩
  · exact (exp_log (by exact_mod_cast (show 0 < b by omega) : (0:ℝ) < b)).symm.le.trans (exp_le_exp.mpr low)
  · apply (pow_le_pow_left₀ (Nat.cast_nonneg B) (Nat.floor_le (by positivity : 0 ≤ R^exponent d)) _).trans
    rw [← Real.rpow_mul_natCast hr.le,exponent,inv_mul_cancel₀ (by positivity),Real.rpow_one]

/-- Uniform single-list-entry estimate with enough slack for any fixed
    polynomial number of entries. -/
theorem wire_budget (d k : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ R : ℝ,
    (log b)^(2/exponent d) ≤ R → R ≤ b → ∀ {N : ℕ} (C : Circuit b N),
    C.layers.length ≤ d → (C.wires:ℝ) ≤ b * R^exponent d →
    (b:ℝ)^k * C.probability R ≤ exp (-(R^exponent d)) := by
  filter_upwards [real_scales d k,eventually_ge_atTop 21] with b hs hb
  intro R hlo hrb N C hdep hw
  obtain ⟨hr,B,hB,hBd,hk,hbB,hR,high⟩ := hs R hlo hrb
  have wide : R^exponent d ≤ (B:ℝ)^8 := by linarith [gap hB 1 8 (by decide)]
  have h := finite_wire C hdep hb hB hBd hbB hR hrb
    (hw.trans (mul_le_mul_of_nonneg_left wide (by positivity)))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b:ℝ)^k)).trans ?_
  have he := times_exp (power_exp hbB (by positivity) k)
    (times_exp (times_exp (exp_self 72) (power_exp hbB (by positivity) 2) (by positivity))
      (le_refl (exp (-((B:ℝ)^8)))) (exp_pos _).le) (by positivity)
  apply he.trans; rw [exp_le_exp]; push_cast
  linarith only [gap hB 1 8 (by decide),gap hB 2 8 (by decide),hB,high,
    mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) B)]

/-- Theorem 1. The success probability is over two independent uniform
    b-bit primes, including the diagonal, with either factor admissible. -/
theorem superlinear_wires (d : ℕ) (_hd : 1 ≤ d) :
    ∃ C ε c : ℝ, 0 < C ∧ 0 < ε ∧ 0 < c ∧ ∀ᶠ b : ℕ in atTop, ∀ R : ℝ,
      (log b)^C ≤ R → R ≤ b → ∀ {N : ℕ} (A : Circuit b N),
      A.layers.length ≤ d → (A.wires:ℝ) ≤ b * R^ε → A.probability R ≤ exp (-(R^c)) := by
  have he := exponent_pos d
  refine ⟨2/exponent d,exponent d,exponent d,by positivity,he,he,?_⟩
  simpa only [pow_zero,one_mul] using wire_budget d 0

/-- The entries may have different signal-array sizes. -/
def listProbability {J : ℕ} {n : Fin J → ℕ} (A : ∀ i, Circuit b (n i)) (R : ℝ) :=
  success b fun x p => ∃ i, Hit R ((A i).predict x) p

private theorem mem_winning {D : Input b → Word b → Prop} {u : ℕ × ℕ} :
    u ∈ winning D ↔ u ∈ primes b ×ˢ primes b ∧
      (D (productBits b u) (bits b u.1) ∨ D (productBits b u) (bits b u.2)) := mem_filter

theorem list_union {J : ℕ} {n : Fin J → ℕ} (A : ∀ i, Circuit b (n i)) (R : ℝ) :
    listProbability A R ≤ ∑ i, (A i).probability R := by
  let F := fun i x p => Hit R ((A i).predict x) p
  have sub : winning (fun x p => ∃ i, F i x p) ⊆ univ.biUnion (fun i => winning (F i)) := by
    intro u h
    obtain ⟨hu,hi⟩ := mem_winning.mp h
    rcases hi with ⟨i,h⟩|⟨i,h⟩
    · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_winning.mpr ⟨hu,Or.inl h⟩⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_winning.mpr ⟨hu,Or.inr h⟩⟩
  change ((winning (fun x p => ∃ i, F i x p)).card:ℝ)/((primes b).card:ℝ)^2 ≤
    ∑ i, ((winning (F i)).card:ℝ)/((primes b).card:ℝ)^2
  rw [← sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)) (by positivity)

/-- Common independent random seed, with arbitrary correlations between the
    lists' entries. The budget is imposed on each entry separately. -/
theorem randomized_lists (d k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ R : ℝ, (log b)^(2/exponent d) ≤ R → R ≤ b →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ), (∀ w, 0 ≤ μ w) → (∑ w, μ w) = 1 →
      ∀ {J : ℕ} {n : Ω → Fin J → ℕ} (A : ∀ w i, Circuit b (n w i)), J ≤ b^k →
      (∀ w i, (A w i).layers.length ≤ d) →
      (∀ w i, ((A w i).wires:ℝ) ≤ b * R^exponent d) →
      (∑ w, μ w * listProbability (A w) R) ≤ exp (-(R^exponent d)) := by
  filter_upwards [wire_budget d k,eventually_ge_atTop 1] with b h hb
  intro R hlo hrb Ω _ μ nn norm J n A hJ dep wires
  have bd (w) : listProbability (A w) R ≤ exp (-(R^exponent d)) := by
    apply (list_union (A w) R).trans
    have p : 0 < (b:ℝ)^k := by positivity
    apply le_of_mul_le_mul_left _ p
    rw [mul_sum]
    refine (sum_le_sum fun i _ => h R hlo hrb (A w i) (dep w i) (wires w i)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (exp_pos _).le
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (bd w) (nn w)).trans_eq ?_
  rw [← sum_mul,norm,one_mul]

#print axioms randomized_lists
#print axioms finite_wire
#print axioms wire_budget
#print axioms superlinear_wires
end AlignedCells
