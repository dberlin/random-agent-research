module

public import AffineMem.TwoBit
public import AffineMem.LastCut
public import AffineMem.OneCopy
public import AffineMem.Stability2
public import AffineMem.MixPhi
public import AffineMem.Attain

/-! # The two-bit source: lower bounds

Equation (7) as a lower bound for all chains, and its three consequences: `7N/2` at every length,
the exact one-copy value, and the uniform gap `10^(-14)` at odd lengths. -/

@[expose] public section

namespace AffineMemory

open Finset Module

theorem tbEnc_injective : Function.Injective tbEnc := by
  intro u v h
  funext j
  have h0 := congrFun (congrFun h 0) ⟨0, by decide⟩
  have h1 := congrFun (congrFun h 1) ⟨0, by decide⟩
  fin_cases j
  · exact h0
  · exact h1

theorem finrank_tbC : finrank (ZMod 2) tbC = 2 := by
  unfold tbC
  rw [LinearMap.finrank_range_of_inj tbEnc_injective]
  simp

theorem tbW_zero : ∀ j, 0 < j → j < 3 + 1 → tbW j = 0 := by
  intro j _ h; unfold tbW; rw [ite_eq_right (by omega)]

theorem tbW_four : tbW (3 + 1) = 1 := rfl

theorem tb_card : ∑ i, Fintype.card (tbκ i) = 7 := by decide

theorem tb_card_last : Fintype.card (tbκ (Fin.last (3 + 1))) = 2 := by decide

/-- The last two blocks agree. -/
def tbψ (z : Blk tbκ (Fin.last 3).castSucc) : Blk tbκ (Fin.last (3 + 1)) :=
  fun j => z (Fin.cast (by decide) j)

theorem tbψ_injective : Function.Injective tbψ := by
  intro z z' h
  funext j
  exact congrFun h (Fin.cast (by decide) j)

theorem tbψ_spec : ∀ y ∈ tbC, y (Fin.last (3 + 1)) = tbψ (y (Fin.last 3).castSucc) := by
  rintro _ ⟨u, rfl⟩
  funext j
  simp [tbEnc, tbψ]

/-- Order `2/3` corresponds to `t = 2`. -/
theorem two_thirds : (2 / 3 : ℝ) / (1 - 2 / 3) = 2 := by norm_num

section Vars

variable (N : ℕ)

/-- The first bit of every copy. -/
def tbX (y : Blocks (κN N tbκ)) : Fin N → ZMod 2 := fun c => y 0 (c, ⟨0, by decide⟩)
/-- The second bit of every copy. -/
def tbY (y : Blocks (κN N tbκ)) : Fin N → ZMod 2 := fun c => y 1 (c, ⟨0, by decide⟩)
/-- The parity bit of every copy. -/
def tbZ (y : Blocks (κN N tbκ)) : Fin N → ZMod 2 := fun c => y 2 (c, ⟨0, by decide⟩)

/-- Encode `N` copies. -/
def tbEncN (u : (Fin N → ZMod 2) × (Fin N → ZMod 2)) : Blocks (κN N tbκ) :=
  fun i k => tbEnc ![u.1 k.1, u.2 k.1] i k.2

variable {N}

theorem tbEncN_eq {y : Blocks (κN N tbκ)} (hy : y ∈ powN N tbC) :
    y = tbEncN N (tbX N y, tbY N y) := by
  funext i k
  obtain ⟨c, j⟩ := k
  obtain ⟨u, hu⟩ : copyMap N tbκ c y ∈ tbC := (Submodule.mem_iInf _).1 hy c
  have hy' : ∀ i j, y i (c, j) = tbEnc u i j := fun i j => (congrFun (congrFun hu i) j).symm
  have e : ![tbX N y c, tbY N y c] = u := by
    funext l
    fin_cases l
    · exact hy' 0 _
    · exact hy' 1 _
  change y i (c, j) = tbEnc ![tbX N y c, tbY N y c] i j
  rw [e]; exact hy' i j

theorem tbEncN_mem (u : (Fin N → ZMod 2) × (Fin N → ZMod 2)) : tbEncN N u ∈ powN N tbC :=
  (Submodule.mem_iInf _).2 fun c => ⟨![u.1 c, u.2 c], rfl⟩

theorem tbZ_eq {y : Blocks (κN N tbκ)} (hy : y ∈ powN N tbC) : tbZ N y = tbX N y + tbY N y := by
  funext c
  have := congrFun (congrFun (tbEncN_eq hy) 2) (c, ⟨0, by decide⟩)
  exact this

/-- Equation (7), lower bound: any number below `4N + (S - h - H(f(U)))` for all laws and labels is
below the unrestricted cost. -/
theorem tb_lower {d : ℝ}
    (h : ∀ R : (Fin N → ZMod 2) × (Fin N → ZMod 2) → ℝ, IsLaw R →
      ∀ f : (Fin N → ZMod 2) × (Fin N → ZMod 2) → Fin (2 ^ N), d ≤ 4 * N + tbObj R f) :
    ((d : ℝ) : EReal) ≤ costA (ENNReal.ofReal (2 / 3)) tbC tbW N := by
  refine costA_last_cut (n := 3) tbC tbW_zero tbψ tbψ_injective tbψ_spec (by norm_num) (by norm_num)
    N ?_
  intro R hR hs f
  rw [two_thirds, finrank_tbC]
  let U : Blocks (κN N tbκ) → (Fin N → ZMod 2) × (Fin N → ZMod 2) := fun y => (tbX N y, tbY N y)
  have hdet : ∀ y, R y ≠ 0 → y = tbEncN N (U y) := fun y hy => tbEncN_eq (hs y hy)
  have hRU : IsLaw (pushLaw U R) := pushLaw_isLaw U hR
  have hcast : 2 ^ (N * tbW (3 + 1)) = 2 ^ N := by rw [tbW_four, mul_one]
  let f' : (Fin N → ZMod 2) × (Fin N → ZMod 2) → Fin (2 ^ N) := fun u =>
    Fin.cast hcast (f (tbEncN N u (Fin.last 3).castSucc))
  have key := h (pushLaw U R) hRU f'
  unfold tbObj at key
  rw [ent_pushLaw_comp, ent_pushLaw_comp, ent_pushLaw_comp, ent_pushLaw_comp] at key
  -- identify the entropies
  have hone : ∀ (i : Fin 5) (_ : tbSize i = 1), Function.Injective
      (fun (z : Blk (κN N tbκ) i) (c : Fin N) => z (c, ⟨0, by unfold tbSize; split <;> omega⟩)) := by
    intro i hi z z' hz
    funext k
    obtain ⟨c, j⟩ := k
    have : j = ⟨0, by unfold tbSize; split <;> omega⟩ := by
      apply Fin.ext; have := j.isLt; simp only; omega
    rw [this]; exact congrFun hz c
  have h0 : Hr R (fun y => y (0 : Fin 5)) = Hr R (tbX N) :=
    (Hr_injective (R := R) (fun y : Blocks (κN N tbκ) => y 0) (hone 0 (by decide))).symm
  have h1 : Hr R (fun y => y (1 : Fin 5)) = Hr R (tbY N) :=
    (Hr_injective (R := R) (fun y : Blocks (κN N tbκ) => y 1) (hone 1 (by decide))).symm
  have h2 : Hr R (fun y => y (2 : Fin 5)) = Hr R (fun y => tbX N y + tbY N y) := by
    rw [← Hr_congr (f := tbZ N) fun y hy => tbZ_eq (hs y hy)]
    exact (Hr_injective (R := R) (fun y : Blocks (κN N tbκ) => y 2) (hone 2 (by decide))).symm
  have hR' : entropyBits R = Hr R U := by
    rw [← Hr_id R]
    exact Hr_eq_of_det hR U _ (tbEncN N) U hdet fun _ _ => rfl
  have h3 : Hr R (fun y => y (Fin.last 3).castSucc) = Hr R U := by
    refine Hr_eq_of_det hR U _ (fun u => tbEncN N u (Fin.last 3).castSucc)
      (fun z => (fun c => z (c, ⟨0, by decide⟩), fun c => z (c, ⟨1, by decide⟩))) ?_ ?_
    · intro y hy
      exact congrFun (hdet y hy) _
    · intro y hy
      have e := hdet y hy
      have e0 : tbX N y = fun c => y (Fin.last 3).castSucc (c, ⟨0, by decide⟩) := by
        funext c
        rw [congrFun (congrFun e (Fin.last 3).castSucc) (c, ⟨0, by decide⟩)]
        rfl
      have e1 : tbY N y = fun c => y (Fin.last 3).castSucc (c, ⟨1, by decide⟩) := by
        funext c
        rw [congrFun (congrFun e (Fin.last 3).castSucc) (c, ⟨1, by decide⟩)]
        rfl
      exact Prod.ext e0 e1
  have hf : Hr R (fun y => f (y (Fin.last 3).castSucc)) = Hr R (fun y => f' (U y)) := by
    rw [Hr_injective (R := R) (fun y => f (tbEncN N (U y) (Fin.last 3).castSucc))
      (Fin.cast_injective hcast)]
    exact Hr_congr fun y hy => by rw [← hdet y hy]
  rw [Fin.sum_univ_three]
  have a0 : Hr R (fun y => y (0 : Fin 3).castSucc.castSucc) = Hr R (tbX N) := h0
  have a1 : Hr R (fun y => y (1 : Fin 3).castSucc.castSucc) = Hr R (tbY N) := h1
  have a2 : Hr R (fun y => y (2 : Fin 3).castSucc.castSucc) =
    Hr R (fun y => tbX N y + tbY N y) := h2
  rw [a0, a1, a2, h3, hf, hR']
  have k0 : entropyBits (pushLaw (fun ω => (U ω).1) R) = Hr R (tbX N) := rfl
  have k1 : entropyBits (pushLaw (fun ω => (U ω).2) R) = Hr R (tbY N) := rfl
  have k2 : entropyBits (pushLaw (fun ω => (U ω).1 + (U ω).2) R) =
    Hr R (fun y => tbX N y + tbY N y) := rfl
  have k3 : entropyBits (pushLaw U R) = Hr R U := rfl
  have k4 : entropyBits (pushLaw (fun ω => f' (U ω)) R) = Hr R (fun y => f' (U y)) := rfl
  rw [k0, k1, k2, k3, k4] at key
  push_cast
  linarith

/-- The pair inequalities: `2S ≥ 3h`. -/
theorem tb_pairs {G : Type} [Fintype G] [AddCommGroup G] {R : G × G → ℝ}
    (hR : IsLaw R) :
    3 * entropyBits R ≤ 2 * (Hr R Prod.fst + Hr R Prod.snd + Hr R (fun u => u.1 + u.2)) := by
  have h1 : entropyBits R ≤ Hr R Prod.fst + Hr R Prod.snd := by
    rw [← Hr_id R]; exact Hr_pair_le hR Prod.fst Prod.snd
  have h2 : entropyBits R ≤ Hr R Prod.fst + Hr R (fun u => u.1 + u.2) := by
    rw [← Hr_id R]
    refine (Hr_le_of_det hR (fun u : G × G => (u.1, u.1 + u.2)) (fun u => u)
      (fun p => (p.1, p.2 - p.1)) fun u _ => ?_).trans (Hr_pair_le hR _ _)
    simp
  have h3 : entropyBits R ≤ Hr R Prod.snd + Hr R (fun u => u.1 + u.2) := by
    rw [← Hr_id R]
    refine (Hr_le_of_det hR (fun u : G × G => (u.2, u.1 + u.2)) (fun u => u)
      (fun p => (p.2 - p.1, p.1)) fun u _ => ?_).trans (Hr_pair_le hR _ _)
    simp
  linarith

theorem Hr_label_le {Ω : Type*} [Fintype Ω] {R : Ω → ℝ} (hR : IsLaw R) {n : ℕ}
    (f : Ω → Fin (2 ^ n)) : Hr R f ≤ n := by
  refine (Hr_le_logb_card hR f).trans (le_of_eq ?_)
  rw [Fintype.card_fin]; push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem Hr_label_le_ent {Ω A : Type*} [Fintype Ω] [Fintype A] {R : Ω → ℝ} (hR : IsLaw R)
    (f : Ω → A) : Hr R f ≤ entropyBits R := by
  rw [← Hr_id R]; exact Hr_comp_le hR (fun u => u) f

/-- `A_N ≥ 7N/2`. -/
theorem tb_costA_ge (N : ℕ) :
    (((N : ℝ) * (7 / 2) : ℝ) : EReal) ≤ costA (ENNReal.ofReal (2 / 3)) tbC tbW N := by
  refine tb_lower fun R hR f => ?_
  have h1 := tb_pairs hR
  have h2 := Hr_label_le hR f
  have h3 := Hr_label_le_ent hR f
  unfold tbObj
  unfold Hr at h1 h2 h3
  linarith

/-- `A_1 ≥ 4 - log₂ (2(3+√3)/9)`. -/
theorem tb_costA_one_ge :
    ((4 - Real.logb 2 tbM : ℝ) : EReal) ≤ costA (ENNReal.ofReal (2 / 3)) tbC tbW 1 := by
  refine tb_lower fun R hR f => ?_
  let e : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) → ZMod 2 × ZMod 2 := fun u => (u.1 0, u.2 0)
  let d : ZMod 2 × ZMod 2 → (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) :=
    fun p => (fun _ => p.1, fun _ => p.2)
  have hde : ∀ u, d (e u) = u := by
    rintro ⟨x, y⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  have he : Function.Injective e := Function.LeftInverse.injective hde
  have he0 : Function.Injective (fun x : Fin 1 → ZMod 2 => x 0) := by
    intro x y h; funext i; fin_cases i; exact h
  have h := one_copy_bound (pushLaw_isLaw e hR) (fun p => f (d p))
  rw [entropyBits_pushLaw_injective he] at h
  unfold Hr at h
  rw [ent_pushLaw_comp, ent_pushLaw_comp, ent_pushLaw_comp, ent_pushLaw_comp] at h
  simp only [hde] at h
  have a0 := Hr_injective (R := R) (Prod.fst) he0
  have a1 := Hr_injective (R := R) (Prod.snd) he0
  have a2 := Hr_injective (R := R) (fun u => u.1 + u.2) he0
  unfold Hr at a0 a1 a2
  simp only [Pi.add_apply] at a2
  unfold tbObj
  simp only [e] at h
  rw [a0, a1, a2] at h
  push_cast
  linarith

/-- The uniform gap at odd lengths: `A_N ≥ 7N/2 + 10^(-14)`. -/
theorem tb_costA_odd_ge {N : ℕ} (hN : ¬ 2 ∣ N) :
    (((N : ℝ) * (7 / 2) + 1 / 10 ^ 14 : ℝ) : EReal) ≤
      costA (ENNReal.ofReal (2 / 3)) tbC tbW N := by
  refine tb_lower fun R hR f => ?_
  by_contra hcon
  push Not at hcon
  have h1 := tb_pairs hR
  have h2 := Hr_label_le hR f
  have h3 := Hr_label_le_ent hR f
  let Z : Fin (2 + 1) → (Fin N → ZMod 2) × (Fin N → ZMod 2) → (Fin N → ZMod 2) :=
    ![Prod.fst, Prod.snd, fun u => u.1 + u.2]
  have hU : Hr R (fun u i => Z i u) = entropyBits R := by
    rw [← Hr_id R]
    exact Hr_eq_of_det hR (fun u => u) _ (fun u i => Z i u) (fun z => (z 0, z 1))
      (fun _ _ => rfl) fun _ _ => rfl
  have hS : ∑ i, Hr R (Z i) = Hr R Prod.fst + Hr R Prod.snd + Hr R (fun u => u.1 + u.2) := by
    rw [Fin.sum_univ_three]; rfl
  have heps : (2 : ℝ) / 10 ^ 14 ≤ stabEps 2 := by unfold stabEps; norm_num
  unfold tbObj at hcon
  have k : ∀ {A : Type} [Fintype A] (g : (Fin N → ZMod 2) × (Fin N → ZMod 2) → A),
    entropyBits (pushLaw g R) = Hr R g := fun g => rfl
  rw [k, k, k, k] at hcon
  refine hN (stability (r := 2) le_rfl hR Z ?_ (n := N) (fun z => f (z 0, z 1)) ?_ ?_ ?_)
  · intro u _
    rw [Fin.sum_univ_three]
    change u.1 + u.2 + (u.1 + u.2) = 0
    exact bin_add_self _
  · rw [hU, hS]; push_cast; linarith
  · rw [hU]
    change entropyBits R - Hr R f ≤ _
    linarith
  · change (N : ℝ) - Hr R f ≤ _
    linarith

end Vars

end AffineMemory
