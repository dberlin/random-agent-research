module

public import LayerStable

@[expose] public section
noncomputable section
namespace Layer
open Finset JumpCharge RadiusCascade StablePack

variable {I E : Type*} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Cube I → E} {d k s l : ℕ} {h : ℝ}

theorem tr_cost (k : ℕ) (hs : s < l) (hl : l ≤ d) :
    ((2:ℝ)^(l-s+1)) ^ 2 * (9*(3*((k:ℝ)+d))^(l-s)) * amp s l ≤
      B d k ^ (2*(l-s)) := by
  have he : (l.choose s:ℝ) ≤ (d:ℝ)^(l-s) := by
    rw [← Nat.choose_symm hs.le]
    exact_mod_cast (Nat.choose_le_pow l (l-s)).trans (Nat.pow_le_pow_left hl _)
  have hb : B d k ^ 2 = 16384 * d * ((k:ℝ)+d) := by
    rw [B,mul_pow,Real.sq_sqrt (by positivity)]; ring
  have hn : (144:ℝ) ≤ 144^(l-s) := le_self_pow₀ (by norm_num) (by omega)
  unfold amp
  rw [pow_mul,hb]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity)).trans ?_
  calc
    _ = 144 * (24 * (d:ℝ) * ((k:ℝ)+d))^(l-s) := by
      rw [pow_add,pow_add]
      simp only [mul_pow,show (24:ℝ) = 2^2 * 3 * 2 by norm_num,← pow_mul]
      ring
    _ ≤ (144:ℝ)^(l-s)*(24 * (d:ℝ) * ((k:ℝ)+d))^(l-s) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
      linarith only [show 0 ≤ (d:ℝ) * ((k:ℝ)+d) by positivity]

theorem pre_ge (hd : 0 < d) (k : ℕ) : 1 ≤ prefactor d k := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (1:ℝ) ≤ Real.sqrt ((k:ℝ)+d) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h₁)) (one_le_pow₀ (by norm_num))) h₂

def fee (F : Cube I → E) (d k s : ℕ) (h : ℝ) := prefactor d k * direct (L F) (coverSize F) h s

theorem fee_nn (F : Cube I → E) (d k s : ℕ) (hh : 0 ≤ h) : 0 ≤ fee F d k s h := by
  unfold fee prefactor direct L
  split_ifs <;> positivity

private theorem choose_bins (hs : 0 < s) (hsd : s ≤ d) (hp : 0 < L F s) (hh : 0 < h)
    (k : ℕ) (hsml : fee F d k s h < 1) :
    ∃ K : ℕ, s*K ≤ coverSize F s ∧ 256 * h^2 * (K:ℝ)^s ≤ L F s ^ 2 ∧
    ∀ m : ℕ, 0 < m → K < 2*(4*s*(s+1)*(2*(k+d+1)))*m →
      4 * (20 * 9^d * (2 * (d:ℝ) / Real.sqrt m)) ≤ fee F d k s h := by
  let δ := direct (L F) (coverSize F) h s
  have hd := hs.trans_le hsd
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hsd' : (s:ℝ) ≤ d := by exact_mod_cast hsd
  have hδ : δ < 1 := by
    by_contra! hn
    exact hsml.not_ge (one_le_mul_of_one_le_of_one_le (pre_ge hd k) hn)
  have hr := cover_pos hs hp
  have he : δ = (coverSize F s:ℝ)^(-(1/2:ℝ)) + (h / L F s)^(1/(s:ℝ)) := by
    unfold δ direct at *
    rw [ite_eq_right hs.ne'] at hδ ⊢
    exact min_eq_right (le_of_not_ge fun h => hδ.not_ge (le_min le_rfl h))
  rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← one_div] at he
  have hδp : 0 < δ := by rw [he]; positivity
  let a : ℝ := 16*d*δ
  have ha : 0 < a := by unfold a; positivity
  let K := ⌊(1/a)^2⌋₊
  have hk : Real.sqrt K * a ≤ 1 := by
    rw [← le_div_iff₀ ha,Real.sqrt_le_left (by positivity)]
    exact Nat.floor_le (by positivity)
  have hr' : s*K ≤ coverSize F s := by
    have hb : Real.sqrt s * (1/Real.sqrt (coverSize F s)) ≤ a := by
      have h₁ : Real.sqrt s ≤ 16*d := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      exact mul_le_mul h₁ (by rw [he]; exact le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
    have hc := (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg K)).trans hk
    rw [← mul_assoc,mul_one_div,div_le_one (by positivity),← Real.sqrt_mul (by positivity),
      Real.sqrt_le_sqrt_iff (by positivity),mul_comm] at hc
    exact_mod_cast hc
  have hh' : 256 * h^2 * (K:ℝ)^s ≤ L F s ^ 2 := by
    have hb : 16 * (h/L F s)^(1/(s:ℝ)) ≤ a := by
      unfold a
      exact mul_le_mul (by linarith) (by rw [he]; exact le_add_of_nonneg_left (by positivity))
        (by positivity) (by positivity)
    have hc := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg K)).trans hk) s
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity),
      Real.rpow_one,one_pow,← mul_div_assoc,← mul_div_assoc,div_le_one hp] at hc
    have ht : (16:ℝ) ≤ 16^s := le_self_pow₀ (by norm_num) hs.ne'
    have hl := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hh.le)
      (show 0 ≤ Real.sqrt K ^ s by positivity)).trans hc
    have ht' := (sq_le_sq₀ (by positivity) hp.le).mpr hl
    rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm s 2,pow_mul,Real.sq_sqrt (by positivity)] at ht'
    linarith only [ht']
  refine ⟨K,hr',hh',?_⟩
  intro m hm hkm
  have hkm' : (1/a)^2 ≤ 64 * (d:ℝ)^2 * ((k:ℝ)+d) * m := by
    have hu : (1/a)^2 < (K:ℝ)+1 := Nat.lt_floor_add_one _
    have hl : (K:ℝ)+1 ≤ 2*(4*s*((s:ℝ)+1)*(2*(k+(d:ℝ)+1)))*m := by exact_mod_cast hkm
    refine hu.le.trans (hl.trans ?_)
    have ht : (k:ℝ)+d+1 ≤ 2*((k:ℝ)+d) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv : (s:ℝ)*(s+1) ≤ d*(2*(d:ℝ)) := mul_le_mul hsd' (by linarith) (by positivity) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hv ht (by positivity) (by positivity))
      (Nat.cast_nonneg (α := ℝ) m)]
  have he' : 1/a ≤ 8*d*Real.sqrt ((k:ℝ)+d)*Real.sqrt m := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [hkm']
  rw [div_le_iff₀ ha] at he'
  change _ ≤ prefactor d k * δ
  unfold prefactor
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  unfold a at he'
  linarith only [mul_le_mul_of_nonneg_right he' (show 0 ≤ (9:ℝ)^d * d by positivity),
    show 0 ≤ (d:ℝ)^3 * 9^d * Real.sqrt ((k:ℝ)+d) * δ * Real.sqrt m by positivity]

theorem pack (hs : 0 < s) (hsd : s ≤ d) (hp : 0 < L F s) (hh : 0 < h)
    (k : ℕ) (hsml : fee F d k s h < 1) :
    let t := 2*(k+d+1)
    ∃ m : ℕ, 0 < m ∧ 4 * (20 * 9^d * (2 * (d:ℝ) / Real.sqrt m)) ≤ fee F d k s h ∧
    ∃ A ⊆ level I s, (∀ S ∈ A, Stable F s d S) ∧
    ∃ U : Fin t → Fin m → Finset I, ∃ H : Fin t → Finset I,
    (∀ i, Pairwise fun a b => Disjoint (U i a) (U i b)) ∧
    (∀ i a, U i a ⊆ H i ∧ 64*h^2 ≤ inside A (w F) (U i a)) ∧
    ∀ S : Finset I, S.card ≤ k+s → Fintype.card (Fin t) ≤ 2*(univ.filter fun i => Disjoint S (H i)).card := by
  intro t
  obtain ⟨K,hk,hR,hc⟩ := choose_bins hs hsd hp hh k hsml
  have hn : ¬K < 4*s*(s+1)*t := by
    intro h
    have h' := hc 1 (by decide) (by rw [mul_one]; unfold t at h; omega)
    rw [Nat.cast_one,Real.sqrt_one,div_one] at h'
    have hd : (1:ℝ) ≤ d := by exact_mod_cast hs.trans_le hsd
    have he : (1:ℝ) ≤ 9^d := one_le_pow₀ (by norm_num)
    nlinarith
  have hK : 0 < K := lt_of_lt_of_le (by unfold t; positivity) (not_lt.mp hn)
  obtain ⟨A,ha,hst,hM,hv⟩ := stable_family hs hsd hp hK hk
  rcases grouped_packing (k+d) (by positivity : 0 < L F s ^ 2) hs
    (fun S hS => (mem_filter.mp (ha hS)).2) (fun S _ => w_nn F S) hM hv hR with
    h|⟨m,hm,hm',U,H,_,hd,hu,_,hmiss⟩
  · exact (hn h).elim
  refine ⟨m,hm,hc m hm hm',A,ha,hst,U,H,fun i => (hd i).2,fun i a => ⟨(hu i a).1,(hu i a).2.2⟩,?_⟩
  intro S hS
  rw [Fintype.card_fin]
  unfold t
  have := hmiss S (by omega)
  omega

end Layer
#print axioms Layer.pack
