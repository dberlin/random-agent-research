import FlatLoss

/-! Work with the unnormalized sum of the logarithms of the column
cell densities. Adding the constant |Y| log₂(N/|Y|) would give |Y| times
the entropy deficit, but differences do not require a nonempty Y. -/
namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n : ℕ}

def potential (Y : Finset (Cube n)) (W : Space n) : ℝ :=
  bits Y (perp W) - Y.card * (dim (perp W) : ℝ)

lemma potential_mono (Y : Finset (Cube n)) : Monotone (potential Y) := by
  intro U W h
  unfold potential
  linarith only [bits_rank Y (perp_anti h)]

lemma potential_super (Y : Finset (Cube n)) (W K : Space n) :
    potential Y K - potential Y (W ⊓ K) ≤ potential Y (W ⊔ K) - potential Y W := by
  unfold potential
  rw [perp_inf,perp_sup]
  have modl : (dim (perp W) : ℝ) + dim (perp K) =
      dim (perp W ⊓ perp K) + (dim (perp W ⊔ perp K) : ℝ) := by
    exact_mod_cast dim_mod (perp W) (perp K)
  linarith only [bits_super Y (perp W) (perp K),congrArg ((Y.card : ℝ) * ·) modl]

lemma potential_nonpos (Y : Finset (Cube n)) (W : Space n) : potential Y W ≤ 0 := by
  unfold potential bits
  rw [sub_nonpos,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy => ?_
  have sub : cell Y (perp W) y ⊆ cell univ (perp W) y := fun x hx =>
    mem_cell.mpr ⟨mem_univ _,(mem_cell.mp hx).2⟩
  have h := card_le_card sub
  rw [cell_all] at h
  exact (logb_le_logb_of_le (b := 2) (by norm_num) (cell_pos _ hy)
    (show ((cell Y (perp W) y).card : ℝ) ≤ 2 ^ dim (perp W) by exact_mod_cast h)).trans_eq
      (by rw [logb_pow,logb_self_eq_one (by norm_num : (1:ℝ) < 2),mul_one])

lemma potential_start (Y : Finset (Cube n)) (hY : 0 < (Y.card : ℝ)) :
    potential Y ⊥ = -((Y.card : ℝ) * logb 2 (2^n / Y.card)) := by
  have eq (y : Cube n) : cell Y ⊤ y = Y := by ext; simp [mem_cell]
  have dimtop : dim (⊤ : Space n) = n := by simp [dim]
  unfold potential bits
  simp_rw [perp_bot,eq,dimtop]
  rw [sum_const,nsmul_eq_mul,logb_div (by positivity) hY.ne',logb_pow,
    logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  ring

/-- Choose the next slice globally over the upper interval. Subsequent
restrictions can only increase the potential, so the first inequality
charges just the new dimensions, not the whole span. -/
theorem stabilize (Y : Finset (Cube n)) (W : Space n) (penalty : ℝ) :
    ∃ J : Space n, W ≤ J ∧ penalty * ((dim J : ℝ) - dim W) ≤ potential Y J - potential Y W ∧
      ∀ K, potential Y K - potential Y (J ⊓ K) ≤
        penalty * ((dim (J ⊔ K) : ℝ) - dim J) := by
  classical
  let S := (univ : Finset (Space n)).filter (W ≤ ·)
  have hw : W ∈ S := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image S (fun L => potential Y L - penalty * dim L) ⟨_,hw⟩
  have he := (mem_filter.mp hj).2
  refine ⟨J,he,?_,fun K => (potential_super Y J K).trans ?_⟩
  · linarith only [hmax _ hw]
  · have h : J ⊔ K ∈ S := mem_filter.mpr ⟨mem_univ _,he.trans le_sup_left⟩
    linarith only [hmax _ h]

private lemma split_bits (Y : Finset (Cube n)) (U V : Space n) (z : Cube n) (le : V ≤ U) :
    bits Y V = bits (cell Y U z) V + bits (Y \ cell Y U z) V := by
  classical
  let C := cell Y U z
  have sub : C ⊆ Y := fun _ hx => (mem_cell.mp hx).1
  have inside (x) (hx : x ∈ C) : cell C V x = cell Y V x := by
    ext y
    rw [mem_cell,mem_cell (S := Y) (U := V)]
    apply and_congr_left
    intro hy
    change y ∈ cell Y U z ↔ _
    rw [← cell_eq Y (mem_cell.mp hx).2,mem_cell]
    exact and_iff_left (le hy)
  have outside (x) (hx : x ∈ Y \ C) : cell (Y \ C) V x = cell Y V x := by
    ext y
    rw [mem_cell,mem_cell,mem_sdiff]
    apply and_congr_left
    intro hy
    refine and_iff_left (fun h => (mem_sdiff.mp hx).2 ?_)
    have he : cell Y U x = cell Y U z :=
      (cell_eq Y (le hy)).symm.trans (cell_eq Y (mem_cell.mp h).2)
    change x ∈ cell Y U z
    rw [← he]
    exact self_cell _ (mem_sdiff.mp hx).1
  unfold bits
  rw [← sum_sdiff sub,add_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun x hx => by rw [inside x hx])
    (sum_congr rfl fun x hx => by rw [outside x hx])

/-- A single compatible class can be charged against the global gain;
the complementary classes together have nonnegative gain. -/
theorem compatible_gain (Y : Finset (Cube n)) {J K : Space n} (le : J ≤ K) (z : Cube n) :
    let C := cell Y (perp J) z
    bits C (perp K) + C.card * ((dim (perp J) : ℝ) - dim (perp K)) -
      C.card * logb 2 C.card ≤ potential Y K - potential Y J := by
  classical
  intro C
  have sub : C ⊆ Y := fun _ hx => (mem_cell.mp hx).1
  have count : (C.card : ℝ) + (Y \ C).card = Y.card := by
    exact_mod_cast (Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card sub)
  have full : bits C (perp J) = (C.card : ℝ) * logb 2 C.card := by
    unfold bits
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    have e : cell C (perp J) x = C := by
      ext y; rw [mem_cell]
      exact and_iff_left_of_imp fun hy => (mem_cell.mp (show y ∈ cell Y (perp J) x by
        rw [cell_eq Y (mem_cell.mp hx).2]; exact hy)).2
    rw [e]
  unfold potential
  rw [split_bits Y (perp J) (perp K) z (perp_anti le),split_bits Y (perp J) (perp J) z le_rfl]
  rw [full,← count]
  linarith only [bits_rank (Y \ C) (perp_anti le)]

end
end AffineCoverRank.Flats
