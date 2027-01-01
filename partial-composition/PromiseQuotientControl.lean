module

public import PromiseQuotientLayer

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw Spectral BinExtraction PriceDensity
open scoped Classical
variable {I : Type} [Fintype I] {J : I → Type} [∀ i, Fintype (J i)]
    {g : ∀ i, Promise (Cube (J i))} {r n q k m b d t : ℕ} {K : Finset (Finset I)}

/-- One transversal per length. The input predicate is external: a layer
can be sparse even inside the set of all local quotient characters. -/
structure Panel (K : Finset (Finset I)) (active : Finset I → Prop) (b : ℕ) where
  reps : ℕ → Finset (Finset I)
  distinct : ∀ k, Separate K (reps k)
  length : ∀ k T, Meets K (reps k) T → MinLength K T k
  cover : ∀ k T, active T → MinLength K T k → Meets K (reps k) T
  count : ∀ k, 0 < k → k^k * (reps k).card ≤ b^k

omit [Fintype I] in
lemma Panel.few {active : Finset I → Prop} (P : Panel K active b) (hk : 0 < k)
    (small : b ≤ q^2*k) : (P.reps k).card ≤ ((2*q)^k)^2 := by
  have h := (P.count k hk).trans (Nat.pow_le_pow_left small k)
  rw [mul_pow,mul_comm _ (k^k)] at h
  have l : (P.reps k).card ≤ (q^2)^k := Nat.le_of_mul_le_mul_left h (by positivity)
  apply l.trans
  rw [← pow_mul,← pow_mul,mul_comm 2 k]
  exact Nat.pow_le_pow_left (by omega) _

omit [Fintype I] in
lemma Panel.occupied {active : Finset I → Prop} (P : Panel K active b)
    {T : Finset I} (live : active T) (min : MinLength K T k) : k ≤ b := by
  by_cases h : 0 < k
  · obtain ⟨S,hS,_⟩ := P.cover k T live min
    have e := (Nat.le_mul_of_pos_right (k^k) (card_pos.mpr ⟨S,hS⟩)).trans (P.count k h)
    by_contra! bad
    exact (Nat.pow_lt_pow_left bad h.ne').not_ge e
  omega

lemma minimum_exists (c : Closed K) (T : Finset I) : ∃ k, MinLength K T k := by
  let U := univ.filter (fun S : Finset I => symmDiff S T ∈ K)
  have ne : U.Nonempty := ⟨T,mem_filter.mpr ⟨mem_univ _,by rw [symmDiff_self]; exact c.zero⟩⟩
  obtain ⟨S,hs,h⟩ := exists_min_image U Finset.card ne
  exact ⟨S.card,⟨S,(mem_filter.mp hs).2,rfl⟩,fun A ha => h A (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩

/-- Output support is controlled by minimum length even away from active
characters. For an active character we additionally recover the price
alternative, uniformly for all input degrees with a single linear map. -/
def Admissible (K : Finset (Finset I)) (active : Finset I → Prop) (q b t m n d : ℕ)
    (T : Finset I) := ∃ k, MinLength K T k ∧ k ≤ m ∧
    (active T → k ≤ t ∨ q^2*k ≤ b ∨ n*k ≤ d)

theorem controlled (P : System g r) (hn : 0 < n) (hq : 0 < q) (t m : ℕ)
    (fit : 16384*(4*(2*q))*n ≤ r) (c : Closed K) {active : Finset I → Prop}
    (H : Panel K active b) :
    ∃ L : Kernel J,
      (∀ p : Blocks J → ℝ, (∀ x, |p x| ≤ 2) → ∀ z, |slice P m p z - act L p z| ≤ toll t) ∧
      ∀ d p, Deg (blocks J).coord d p → ∀ T : Finset I, walshCoeff (act L p) T ≠ 0 →
        Admissible K active q b t m n d T := by
  let U := (range (m+1)).filter (fun k => t < k ∧ b ≤ q^2*k)
  have spec (k : ℕ) : ∃ L : Kernel J, k ∈ U →
      (∀ p : Blocks J → ℝ, (∀ x, |p x| ≤ 2) → ∀ z, |act L p z| ≤ 2*(1/64:ℝ)^k) ∧
      ∀ p : Blocks J → ℝ, ∀ T : Finset I,
        (¬Meets K (H.reps k) T → walshCoeff (act L p) T = 0) ∧
        (Meets K (H.reps k) T → Deg (blocks J).coord (n*k-1) p →
          walshCoeff (act L p) T = walshCoeff (slice P m p) T) := by
    by_cases e : k ∈ U
    · obtain ⟨km,h,l⟩ := mem_filter.mp e
      have pos := Nat.zero_lt_of_lt h
      obtain ⟨L,a⟩ := layer_transfer P hn hq pos (Nat.le_of_lt_succ (mem_range.mp km)) fit c
        (H.distinct k) (H.length k) (H.few pos l)
      exact ⟨L,fun _ => a⟩
    exact ⟨fun _ _ => 0,fun h => (e h).elim⟩
  choose A law using spec
  let L : Kernel J := fun z x => column P m x z - ∑ k ∈ U, A k z x
  have expand (p : Blocks J → ℝ) : act L p = fun z => slice P m p z - ∑ k ∈ U, act (A k) p z := by
    funext z
    simp only [act,L,sub_mul,sum_sub_distrib,sum_mul]
    rw [sum_comm (s:=univ) (t:=U),slice_expand]
  refine ⟨L,?_,?_⟩
  · intro p hp z
    rw [expand,sub_sub_cancel]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun k hk => (law k hk).1 p hp z).trans
      (tail_cost U (fun _ h => (mem_filter.mp h).2.1)))
  intro d p hp T nz
  obtain ⟨k,min⟩ := minimum_exists c T
  have zero (j) (hj : j ∈ U) (ne : j ≠ k) : walshCoeff (act (A j) p) T = 0 :=
    ((law j hj).2 p T).1 (fun hit => ne ((H.length _ _ hit).unique min))
  rw [expand,coeff_sub,coeff_sum] at nz
  have cap : k ≤ m := by
    by_contra! big
    have bad := coeff_low (slice_degree P m p) (big.trans_le (min.le c))
    apply nz
    rw [bad,sum_eq_zero (fun j hj => zero j hj (ne_of_lt
      (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)) big))),sub_zero]
  refine ⟨k,min,cap,fun live => ?_⟩
  by_contra! bad
  have mem : k ∈ U := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le cap),bad.1,bad.2.1.le⟩
  apply nz
  rw [sum_eq_single_of_mem k mem zero,((law k mem).2 p T).2 (H.cover k T live min)
    (hp.mono (by omega)),sub_self]

end PartialComposition.PriceQuotient
