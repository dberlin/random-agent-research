module

public import PromisePriceResidual

@[expose] public section
noncomputable section
namespace PartialComposition.PriceDensity
open Finset Spectral BinExtraction ProductLaw Weighted
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n q k t d : ℕ}

abbrev Kernel (J : I → Type) := Cube I → Blocks J → ℝ

def act (K : Kernel J) (p : Blocks J → ℝ) (z : Cube I) := ∑ x, K z x * p x

lemma one_layer (P : System g r) (hn : 0 < n) (hq : 0 < q) (hk : 0 < k)
    (fit : 16384*(4*q)*n ≤ r) (population : Fintype.card I ≤ q^2*k) :
    ∃ K : Kernel J,
      (∀ p : Blocks J → ℝ, (∀ x, |p x| ≤ 2) → ∀ z, |act K p z| ≤ 2*(1/64:ℝ)^k) ∧
      ∀ p : Blocks J → ℝ, ∀ S : Finset I,
        (S.card ≠ k → walshCoeff (act K p) S = 0) ∧
        (S.card = k → Deg (blocks J).coord (n*k-1) p →
          walshCoeff (act K p) S = walshCoeff (avg P p) S) := by
  choose a ha hit using correction_row P hn hq hk fit
  let K : Kernel J := fun z x => layer k (fun y => a y x) z
  have idn (p : Blocks J → ℝ) : act K p = layer k (act a p) := by
    funext z
    exact (layer_row (fun x y => a y x) p z).symm
  refine ⟨K,?_,?_⟩
  · intro p b z
    have bound (y) : |act a p y| ≤ 2*decay q k := by
      apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (mul_le_mul_of_nonneg_left (ha y) (by norm_num : (0:ℝ) ≤ 2))
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [abs_mul,mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (b x) (abs_nonneg _)
    rw [idn]
    apply (layer_bound hq population (by unfold decay; positivity) bound z).trans
    rw [decay,mul_left_comm,← mul_pow,show (2:ℝ)*q*(1/(128*q))=1/64 by field_simp; ring]
  · intro p S
    rw [idn,layer_coeff]
    refine ⟨fun h => ite_eq_right h,fun e d => ?_⟩
    have m : act a p = fun z => avg P p z - slice P (k-1) p z := funext fun z => hit z p d
    rw [ite_eq_left e,m,coeff_sub,coeff_low (slice_degree ..) (by omega),sub_zero]

lemma tail_cost (U : Finset ℕ) (lo : ∀ k ∈ U, t < k) :
    (∑ k ∈ U, 2*(1/64:ℝ)^k) ≤ toll t := by
  let v := U.sup id + 1
  have sub : U ⊆ (range v).image (fun j => j+(t+1)) := by
    intro k hk
    have a : k ≤ U.sup id := le_sup (f:=id) hk
    have b := lo k hk
    exact mem_image.mpr ⟨k-(t+1),mem_range.mpr (by unfold v; omega),by omega⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  rw [sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
  have shift (j : ℕ) : (1/64:ℝ)^(j+(t+1)) = (1/64:ℝ)^j * (1/64:ℝ)^(t+1) :=
    pow_add _ j (t+1)
  simp only [shift,← mul_sum,← sum_mul,toll]
  have a := geom_sum_mul_neg (1/64:ℝ) v
  have s : (∑ j ∈ range v, (1/64:ℝ)^j) ≤ 2 := by linarith [show 0 ≤ (1/64:ℝ)^v by positivity]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ (1/64:ℝ)^(t+1))).trans
  rw [pow_succ,pow_succ,mul_left_comm,show (2:ℝ)*(1/64) = 1/32 by norm_num]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)

/-- A single operator works for all physical degrees. A retained layer
is cheap in at least one of the three currencies: cutoff, population,
or physical degree. -/
lemma corrected (P : System g r) (hn : 0 < n) (hq : 0 < q) (t : ℕ)
    (fit : 16384*(4*q)*n ≤ r) :
    ∃ K : Kernel J,
      (∀ p : Blocks J → ℝ, (∀ x, |p x| ≤ 2) → ∀ z, |avg P p z - act K p z| ≤ toll t) ∧
      ∀ d p, Deg (blocks J).coord d p → ∀ S : Finset I, walshCoeff (act K p) S ≠ 0 →
        S.card ≤ t ∨ q^2*S.card ≤ Fintype.card I ∨ n*S.card ≤ d := by
  let U := (range (Fintype.card I + 1)).filter (fun k => t < k ∧ Fintype.card I ≤ q^2*k)
  have spec (k : ℕ) : ∃ K : Kernel J, k ∈ U →
      (∀ p : Blocks J → ℝ, (∀ x, |p x| ≤ 2) → ∀ z, |act K p z| ≤ 2*(1/64:ℝ)^k) ∧
      ∀ p : Blocks J → ℝ, ∀ S : Finset I,
        (S.card ≠ k → walshCoeff (act K p) S = 0) ∧
        (S.card = k → Deg (blocks J).coord (n*k-1) p →
          walshCoeff (act K p) S = walshCoeff (avg P p) S) := by
    by_cases e : k ∈ U
    · obtain ⟨h,l⟩ := (mem_filter.mp e).2
      obtain ⟨K,a⟩ := one_layer P hn hq (Nat.zero_lt_of_lt h) fit l
      exact ⟨K,fun _ => a⟩
    exact ⟨fun _ _ => 0,fun h => (e h).elim⟩
  choose L law using spec
  let K : Kernel J := fun z x => (∏ i, (P i).selected (z i) (x i)) - ∑ k ∈ U, L k z x
  have expand (p : Blocks J → ℝ) : act K p = fun z => avg P p z - ∑ k ∈ U, act (L k) p z := by
    funext z
    simp only [act,K,sub_mul,sum_sub_distrib,sum_mul,avg]
    rw [sum_comm (s:=univ) (t:=U)]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨K,?_,?_⟩
  · intro p hp z
    rw [expand,sub_sub_cancel]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun k hk => (law k hk).1 p hp z).trans
      (tail_cost U (fun _ h => (mem_filter.mp h).2.1)))
  intro d p hp S nz
  by_contra! bad
  have mem : S.card ∈ U := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ S)),bad.1,bad.2.1.le⟩
  apply nz
  rw [expand,coeff_sub,coeff_sum,sum_eq_single_of_mem S.card mem]
  · rw [((law _ mem).2 p S).2 rfl (hp.mono (by omega)),sub_self]
  intro k hk ne
  exact ((law k hk).2 p S).1 (Ne.symm ne)

end PartialComposition.PriceDensity
