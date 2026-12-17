import DeadlineBound
import EntropyEnvelope

/-! The simultaneous scale of Lemma 3, chosen before any exceptional set.
The family is formed from the actual segment labels and all deletions of
at most D indices; no independence of paths or labels is required. -/
noncomputable section
namespace GrowingBudget
open Finset Real RestrictionEnvelope
open scoped Classical

variable {K : ℝ} {m r w : ℕ}

def groups (V : Finset (Finset (Fin r))) (d : ℕ) :=
  (V ×ˢ (univ.filter fun R : Finset (Fin r) => R.card ≤ d)).image (fun t => t.1 \ t.2)

theorem groups_mem (V : Finset (Finset (Fin r))) {v R : Finset (Fin r)} {d : ℕ}
    (hv : v ∈ V) (hr : R.card ≤ d) : v \ R ∈ groups V d :=
  mem_image.mpr ⟨(v,R),mem_product.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,hr⟩⟩,rfl⟩

theorem groups_card (hk : 1 ≤ K) (V : Finset (Finset (Fin (segments K))))
    (hV : V.card ≤ 2 * segments K) : (groups V (D K)).card ≤ 2^cap K := by
  have hd : 1 ≤ D K := by
    have : 0 < K+1 := by linarith
    unfold D
    exact Nat.one_le_of_lt (by positivity)
  have hseg : segments K + 1 ≤ 2^(depth K+1) := by
    unfold segments
    rw [pow_succ]
    have : 0 < 2^depth K := by positivity
    omega
  have hexp : depth K + 1 + (depth K+1)*D K ≤ cap K := by
    calc
      _ = (D K+1)*(depth K+1) := by ring
      _ ≤ (128*D K)*(depth K+1)^2 := by
        apply Nat.mul_le_mul (by omega)
        rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := rfl
  unfold groups
  refine card_image_le.trans ?_
  rw [card_product]
  have hmask := Law.mask_count (univ.filter fun R : Finset (Fin (segments K)) => R.card ≤ D K)
    (D K) (fun _ h => (mem_filter.mp h).2)
  refine (Nat.mul_le_mul hV (hmask.trans (Nat.pow_le_pow_left hseg _))).trans ?_
  rw [show 2*segments K = 2^(depth K + 1) by rw [pow_succ,mul_comm]; rfl,
    ← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) hexp

/-- All labels at once, at the scale used in the arithmetic argument. -/
theorem common_scale {Ω α ι κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype κ] [Nonempty κ] (p : Ω → ℝ) (X : Ω → ι → Bool)
    (Y : κ → Ω → α) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hk : 1 ≤ K) (hsize : Fintype.card κ ≤ 2^cap K) :
    ∃ s : Scale, InRange K s ∧ ∑ k, liveCorrelation p X (Y k) s.p ≤ 4 / 2^(11*cap K) := by
  let H := cap K
  have hH : 1 ≤ H := cap_pos hk
  let q : ℕ := 2^(12*H-1)
  have e : exp (12 * (H:ℝ) * log 2) = 2 * (q:ℝ) := by
    rw [show (12 * (H:ℝ)) = ((12*H:ℕ):ℝ) by push_cast; rfl,exp_nat_mul,exp_log (by norm_num)]
    unfold q
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 12*H)]
  let u := ((2:ℝ)^(q+q))⁻¹
  have hu : 0 < u := by unfold u; positivity
  have room : 2^q*u ≤ 1 := by
    rw [show u = ((2:ℝ)^(q+q))⁻¹ by rfl,←div_eq_mul_inv,div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..)
  obtain ⟨i,hi,hc⟩ := growing_common_rate p X Y hp hs hH hu hsize room
  have ps : (2:ℝ)^i*u ≤ 1 := (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi.le) hu.le).trans room
  refine ⟨⟨H,2^i*u,by positivity,ps⟩,⟨rfl,?_⟩,hc⟩
  change exp (12 * (H:ℝ) * log 2) * log 2 / 2 ≤ -log (2^i*u) ∧
    -log (2^i*u) ≤ exp (12 * (H:ℝ) * log 2) * log 2
  rw [e,log_mul (by positivity) hu.ne',log_pow]
  unfold u
  rw [log_inv,log_pow,Nat.cast_add]
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le : (i:ℝ) ≤ q)
    (show 0 ≤ log 2 by positivity)
  constructor <;> linarith [show 0 ≤ (i:ℝ)*log 2 by positivity]

/-- An actual one-sided list family on the uniform marked law. -/
theorem Lists.group_scale (hm : 0 < m) (hk : 1 ≤ K) (L : Lists m (segments K) w)
    (hne : L.domain.Nonempty) (V : Finset (Finset (Fin (segments K))))
    (hv : V.Nonempty) (hV : V.card ≤ 2 * segments K) :
    ∃ s : Scale, InRange K s ∧
      (∑ I : ↥(groups V (D K)), liveCorrelation (fun _ : ↥L.domain => (L.domain.card:ℝ)⁻¹)
        (fun x => x.val) (fun x => fun i : Fin (segments K) =>
          if i ∈ I.val then some (L.first x.val i) else none) s.p) ≤ 4 / 2^(11*cap K) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨v,h⟩ := hv
  have : Nonempty ↥(groups V (D K)) := ⟨⟨_,groups_mem V (R := ∅) h (by simp)⟩⟩
  have pos : (L.domain.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
  apply common_scale _ _ _ (fun _ => by positivity) _ hk
  · simpa using groups_card hk V hV
  · simp [pos]

#print axioms groups_card
#print axioms common_scale
#print axioms Lists.group_scale
end GrowingBudget
