module

public import EntropyTail
public import UnorderedGraphTest

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Finset Classical Filter Multi.UnorderedGraphTest

attribute [local instance] decision

def attached (A : Family) {n : ℕ} (G : Finset (Finset (Fin n))) :=
  A.sets.image (appendFresh (targets (code n) (aux n) G))

def shifted (c : ℝ) (s m k : ℕ) := ⌊(s:ℝ)+m+k+c*s/Real.log s⌋₊

private theorem uniform_shift (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)), Graph G → ∀ k ≤ n,
      shifted c (n^3) (base G) k ≤ budget (c+ε/2) (n^3) := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tiny : (fun n : ℕ => Real.log (n:ℝ)) =o[atTop] (fun n => (n:ℝ)) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).comp_tendsto lim
  filter_upwards [eventually_ge_atTop 2,tiny.bound (show 0 < ε/3084 by positivity)] with n big small
  intro G graph k hk
  have sub : G ⊆ (univ : Finset (Fin n)).powersetCard 2 := fun E h =>
    mem_powersetCard.mpr ⟨subset_univ _,graph E h⟩
  have edges : G.card ≤ n^2 := by
    have count := card_le_card sub
    rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_two_right] at count
    exact count.trans ((Nat.div_le_self _ _).trans ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq
      (sq n).symm))
  have cap : base G+k ≤ 514*n^2 := by
    unfold base
    nlinarith [(aux_spec big).2]
  have high : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have lp := Real.log_pos high
  rw [Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (Nat.cast_nonneg _)] at small
  have pay : (base G:ℝ)+k ≤ ε/2 * ((n^3:ℕ):ℝ) / Real.log ((n^3:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat,le_div_iff₀ (by positivity)]
    have bound : (base G:ℝ)+k ≤ 514*(n:ℝ)^2 := by exact_mod_cast cap
    linarith only [mul_le_mul_of_nonneg_right bound lp.le,
      mul_le_mul_of_nonneg_right small (sq_nonneg (n:ℝ))]
  unfold shifted budget
  apply Nat.floor_mono
  rw [add_mul (c:ℝ),add_div]
  linarith only [pay]

/-- The same sequence, indexed at n³, works on every graph and every k
    simultaneously. In particular it is not chosen after the graph test. -/
theorem attached_tail {F : ℕ → Family} (opt : Optimal F) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)), Graph G →
      ∀ k ≤ n, let s := n^3
               let A := attached (F s) G
               A.Nonempty ∧ A.card = (F s).sets.card ∧
               (∀ T ∈ A, Fits T (s+base G+k) ↔ ∃ C, Cover G C ∧ C.card ≤ k) ∧
               ∀ ρ, Tail A s (shifted c s (base G) k) δ c ρ ε := by
  obtain ⟨δ,hd,tail⟩ := presentation_tail opt (c+ε/2) (half_pos he)
  have cube : Tendsto (fun n : ℕ => n^3) atTop atTop := by
    rw [tendsto_atTop]
    intro a
    exact (eventually_ge_atTop a).mono fun n h => h.trans (Nat.le_self_pow (by decide) n)
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_ge_atTop 2,uniform_shift c he,cube.eventually tail,
    cube.eventually (opt 1 zero_lt_one)] with n big shift price good
  intro G graph k hk s A
  have auxOk := (aux_spec big).1
  have equal : A.card = (F s).sets.card := card_image_of_injective _
    (appendFresh_injective (targets_nonconst auxOk))
  refine ⟨good.1.image _,equal,?_,?_⟩
  · intro T h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    exact appended_graph_joint_cost_liftFresh (code_separates _) graph auxOk (good.2.1 _ hB).1 k
  · intro ρ U inst enc width fibres
    have upper := price A equal ρ U enc width fibres
    have sub : A.filter (fun x => Fits {enc x} (shifted c s (base G) k)) ⊆
        A.filter (fun x => Fits {enc x} (budget (c+ε/2) s)) := by
      intro x hx
      obtain ⟨mem,fit⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem,fits_mono fit (shift _ graph _ hk)⟩
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
      (Nat.cast_nonneg _)) (upper.trans_eq ?_)
    congr 1
    unfold s
    ring

end Multi.UnorderedGap.Series
