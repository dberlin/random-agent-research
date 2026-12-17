import WireTransfer
import WireScale

noncomputable section
namespace Wire
open ProductPacking Finset Real
open scoped Classical BigOperators
variable {b : ℕ}

lemma ambient {I : Type} [Fintype I] (A₀ : Finset I) (P : Cube I → Word b → Prop)
    (W t β H m R B : ℝ) (ht : 1 ≤ t) (hb : 0 < β) (hh : 0 ≤ H) (hr : 0 < R)
    (hw : W * exp (-t) ≤ 1) (hp : Packed A₀ P β H) (d : ℕ)
    (budget : Budget (Fintype.card I) W t β H d m R B)
    (hm : m + W/R ≤ A₀.card) (F : Cube I → Word b) (s : I → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hw' : ∑ i, s i ≤ W) (net : Layers b W (d+1) I F s) :
    ((univ.filter fun x => P x (F x)).card:ℝ) ≤ (2:ℝ)^(Fintype.card I) * B := by
  let A := A₀.filter fun i => ¬ R ≤ s i
  have d1 := (sum_overloaded A₀ s hs R).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hs i)).trans hw')
  have d2 := (le_div_iff₀ hr).mpr ((mul_comm _ _).le.trans d1)
  have d3 : (((A₀.filter fun i => R ≤ s i).card):ℝ) + A.card = A₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A₀) (fun i => R ≤ s i)
  have dim : m ≤ A.card := by linarith
  let p := fun i => (⟨some i,id⟩ : Pin I)
  have a := avg_ind (fun x => P x (F x))
  rw [show Fintype.card (Cube I) = 2^(Fintype.card I) by simp [Cube], Nat.cast_pow,Nat.cast_ofNat] at a
  rw [mul_comm,← div_le_iff₀ (by positivity),← a,← avg_fill A]
  apply expect_le univ_nonempty; intro z _
  have act := restrict_active p s hs R hr A z (by
    intro i hi; simp [traffic,p,ind,(not_le.mp (mem_filter.mp hi).2)])
  have h := circuit_bound ht hb hh hw hp d budget A (filter_subset _ _) dim z F s _ act net
  have eq (x : Cube I) : inputs (fun j => (p j).restrict A z) x = fill A z x := by
    funext i; rw [inputs,Pin.restrict_eval]; rfl
  simp_rw [eq] at h; exact h

set_option maxHeartbeats 1200000 in
theorem finite_bound (d : ℕ) (δ r F a t w : ℝ) (C : Word (2*b) → Word b)
    (hb : 21 ≤ b) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hr : r = δ^2/16)
    (hF : 1 ≤ F) (hFr : 4 ≤ F*r^2) (ht : 1000000 * F * 8^d ≤ t) (htb : 3*t*F ≤ b)
    (ha : t^8 ≤ a) (hb' : a^(D (d+2)) ≤ b) (hq : 2 * exp (-(t^2)/2) * b ≤ 1)
    (herr : (b*a/t^7) * err (2*b) t ≤ 1/16) (hw : (b*a/t^7) * exp (-t) ≤ 1)
    (hc : F*(2*b + b + w) ≤ b*a/t^7) (dag : DAG b (d+1) (Fin (2*b)) C w) :
    prob b (succeeds δ C) ≤ 360 * (b:ℝ)^2 * exp (-(3*t)) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have fp : 0 < F := by linarith
  have ft : F ≤ t := by
    have u := (le_mul_of_one_le_right (show 0 ≤ 1000000*F by positivity)
      (show 1 ≤ (8:ℝ)^d from one_le_pow₀ (by norm_num))).trans ht
    linarith
  have ht1 := hF.trans ft
  have tp : 0 < t := by linarith
  have ap := lt_of_lt_of_le (show 0 < t^8 by positivity) ha
  have rp : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1/4 := by nlinarith
  have fr : 4 ≤ F*r := hFr.trans (mul_le_mul_of_nonneg_left (by nlinarith) fp.le)
  have fd : 4 ≤ F*δ := fr.trans (mul_le_mul_of_nonneg_left (by nlinarith) fp.le)
  have fd2 : 4 ≤ F*δ^2 := fr.trans (mul_le_mul_of_nonneg_left (by nlinarith) fp.le)
  have time : 3*t ≤ b/F := (le_div_iff₀ fp).mpr htb
  have room : 4*(b/F) ≤ r^2*b := by rw [← mul_div_assoc,div_le_iff₀ fp]; linarith [mul_le_mul_of_nonneg_left hFr bp.le]
  let m := ⌊r^2*b⌋₊
  let k := ⌊(1/2-r)*b⌋₊
  have hm : (m:ℝ) ≤ r^2*b := Nat.floor_le (by positivity)
  have hk : (k:ℝ) ≤ (1/2-r)*b := Nat.floor_le (mul_nonneg (by linarith) bp.le)
  have hm' : m ≤ b-1 := by
    have h : (m:ℝ) < b := hm.trans_lt (by nlinarith [mul_lt_mul_of_pos_right (show r^2 < 1 by nlinarith) bp])
    have : m < b := by exact_mod_cast h
    omega
  let W := b*a/t^7
  obtain ⟨A,U,s,u,cover,hs,sw,layers⟩ := compile (W:=W) _ C hF (by simpa [W] using hc) dag
  apply transfer δ C A U cover m k _ hb (exp_pos _).le
  · apply (delete_estimate hm' rp.le hk hm).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  · apply (exceptional_bound A U hδ.le).trans
    apply le_trans (mul_le_mul_of_nonneg_right u (by positivity))
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity); rw [exp_le_exp]
    have d2 : 4*(b/F) ≤ δ^2*b := by
      rw [← mul_div_assoc,div_le_iff₀ fp]; linarith only [mul_le_mul_of_nonneg_left fd2 bp.le]
    linarith
  intro c
  let β := δ/4*b
  have βp : 0 < β := by unfold β; positivity
  have pack := product_packed (b:=b) (m:=m) (k:=k) (ρ:=1/2-δ/2) (β:=δ/4) (D:=1/2-r) (H:=F)
    (by omega) (by linarith) (by linarith) (by nlinarith) (by
      rw [show 1/2-r-2*(1/2-δ/2+δ/4)*(1-(1/2-δ/2+δ/4)) = r by nlinarith]; linarith)
    (Nat.lt_floor_add_one _).le
  have scal := scales d 0 1 0 a b t F β F le_rfl ha hb' hF ht (by
    unfold β; linarith only [mul_le_mul_of_nonneg_left fd bp.le]) fp.le
    (by linarith [add_one_le_exp t]) hq herr
  simp only [pow_zero,pow_one,mul_one] at scal
  have dim : (b:ℝ)/F + W/(a/t^4) ≤ (low (2*b) m).card := by
    rw [low_card (by omega), show W/(a/t^4) = b/t^3 by unfold W; field_simp]
    have l := div_le_div_of_nonneg_left bp.le fp (ft.trans (by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 3 by decide)))
    have a' : r^2*b < (m:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have amb := ambient _ _ W t β F (b/F) (a/t^4) (exp (-(3*t))) ht1 βp fp.le
    (by positivity) hw pack d (by simpa using scal) dim _ s hs sw (layers c)
  rw [Fintype.card_fin] at amb
  convert amb using 2
  congr 2
  ext x; simp

#print axioms finite_bound
end Wire
