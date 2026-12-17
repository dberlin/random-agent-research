import SpanFiber
import SliceTransport
import SpanProduct

noncomputable section
namespace Discovery
open GrowingBudget Real Finset Filter
open scoped Classical
variable {m n N : ℕ} {α γ δ : ℝ}

/-- A single estimate in dimension `m` excludes all products extracted in the
`n`-bit slices, even when different slices choose different entropy scales. -/
theorem cut_bound {K : ℝ} (hk : 1 ≤ K) (e : Fin n ↪ Fin m) (P : Program m N) (D : Finset (Input m))
    (hc : ∀ x ∈ D, ∃ v : Fin (segments K + 1) → Fin N, Cut P e (width K n) v x)
    (ha : α*m ≤ n) (hn : tower K < n) (hs : P.Sound N) (hsize : (N:ℝ) ≤ (2:ℝ)^(δ*m))
    (hδ : δ = rate K α γ) (hm : 1 ≤ δ*m)
    (q : Scale) (hq : q.MomentEstimate m) (hg : γ ≤ q.rate)
    (hmap : ∀ s : Scale, InRange K s → ∀ {A B : Finset (Fin n)},
      s.Admissible A B → ∀ g : Fin n ↪ Fin m, q.Admissible (A.map g) (B.map g)) :
    (D.card:ℝ) ≤ (2:ℝ)^((1-δ)*m) := by
  by_contra! hd
  let E := q.exceptional P N
  have he : (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(γ*m*log 2)) := by
    apply (q.exceptional_bound P hs hq).trans
    gcongr
  obtain ⟨z,v,H,hh,hcut⟩ := dense_slice e P (D \ E)
    (fun x hx => hc x (mem_sdiff.mp hx).1)
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨hne,hcost⟩ := fiber_bound hk hnm ha (Nat.zero_lt_of_lt P.source.isLt) hsize
    hδ hm hd he hh
  obtain ⟨L,hL,hprod⟩ := slice_product P e z v H fun x hx => (hcut x hx).2
  obtain ⟨s,hr,hcell⟩ := dense_cells hk hn L (hL.symm ▸ hne) (by rwa [hL])
  obtain ⟨x,hx,A,B,hab,hp⟩ := hprod s hcell
  apply (mem_sdiff.mp (hcut x hx).1).2
  exact mem_biUnion.mpr ⟨(A.map e,B.map e),mem_filter.mpr ⟨mem_univ _,hmap s hr hab e⟩,
    mem_filter.mpr ⟨mem_univ _,transport hp⟩⟩

/-- The constants are uniform in the prescribed coordinate set and the program. -/
def epsilon (α : ℝ) := α^2 / (4 * (segments 4:ℝ)^2)

theorem segments_pos : 0 < segments 4 := by unfold segments; positivity

theorem epsilon_pos (ha : 0 < α) : 0 < epsilon α := by
  have := segments_pos
  unfold epsilon
  positivity

theorem span_budget (ha : 0 < α) (hn : α*m ≤ n) {b : ℕ}
    (hb : (b:ℝ) ≤ epsilon α * m^2) : 4*(segments 4)^2 * b ≤ n^2 := by
  have := segments_pos
  unfold epsilon at hb
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hb
  have h : (4:ℝ)*(segments 4:ℝ)^2 * b ≤ (n:ℝ)^2 := by
    linarith only [hb,pow_le_pow_left₀ (by positivity) hn 2]
  exact_mod_cast h

theorem large_slice (ha : 0 < α) (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 20 ≤ m ∧ 1 ≤ δ*m ∧
      ∀ n : ℕ, α*m ≤ n → tower 4 < n ∧ 2*segments 4 ≤ n := by
  have lim (c : ℝ) (hc : 0 < c) : Tendsto (fun m : ℕ => c*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [eventually_ge_atTop 20,(lim δ hd).eventually (eventually_ge_atTop 1),
    (lim α ha).eventually (eventually_gt_atTop (tower 4)),
    (lim α ha).eventually (eventually_ge_atTop (2*(segments 4:ℝ)))] with m hm hd' ht hw
  refine ⟨hm,hd',fun n hn => ⟨ht.trans_le hn,?_⟩⟩
  exact_mod_cast hw.trans hn

/-- No factor-avoidance hypothesis is needed when the accepted inputs are primes. -/
theorem prime_sound (P : Program m N) (hm : 20 ≤ m)
    (h : ∀ x, P.Accept N x → (value x).Prime) : P.Sound N := by
  intro x hx p hp hs hd
  have hlt : 2^((m+1)/6) < (2:ℕ)^m := Nat.pow_lt_pow_right (by decide) (by omega)
  have hvalue : 2^m ≤ value x := Nat.le_add_right _ _
  have eq := ((h x hx).dvd_iff_eq hp.ne_one).mp hd
  omega

/-- A polynomial factor in the density of primes costs only half the exponent. -/
theorem absorb_density (hd : 0 < δ) : ∀ᶠ m : ℕ in atTop, ∀ a b : ℕ,
    2^m ≤ 3*(m+1)*b → (a:ℝ) ≤ (2:ℝ)^((1-δ)*m) →
    (a:ℝ) ≤ (2:ℝ)^(-(δ/2)*m)*b := by
  have lim : Tendsto (fun m : ℕ => 3*((m:ℝ)+1)) atTop atTop :=
    (tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (by norm_num : (0:ℝ) < 3)
  have ls := lim.eventually (Real.isLittleO_log_id_atTop.bound
    (show 0 < δ * log 2 / 12 by positivity))
  filter_upwards [ls,eventually_ge_atTop 1] with m hl hm a b hb ha
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hpoly : (3:ℝ)*(m+1) ≤ (2:ℝ)^(δ/2*m) := by
    change ‖log (3*((m:ℝ)+1))‖ ≤ _ * ‖3*((m:ℝ)+1)‖ at hl
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 3*((m:ℝ)+1))] at hl
    rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by norm_num : (0:ℝ) < 2)]
    linarith only [(le_abs_self _).trans hl,
      mul_le_mul_of_nonneg_left hm' (show 0 ≤ δ * log 2 by positivity)]
  have hc : (2:ℝ)^m ≤ (2:ℝ)^(δ/2*m)*b :=
    le_trans (show (2:ℝ)^m ≤ 3*((m:ℝ)+1)*b by exact_mod_cast hb)
      (mul_le_mul_of_nonneg_right hpoly (by positivity))
  apply ha.trans
  calc
    (2:ℝ)^((1-δ)*m) = (2:ℝ)^(-(δ/2)*m-δ/2*m) * (2:ℝ)^m := by
      rw [← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 2),sub_add_cancel]

#print axioms cut_bound
#print axioms span_budget
#print axioms prime_sound
#print axioms absorb_density
end Discovery
