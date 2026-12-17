import TCCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace TapeCrossings
open Finset Filter Real
open scoped Classical

/-- One witness p must account for all matches; exchanging p and q is allowed. -/
def Accurate (n N : ℕ) (f : Format (width n)) (δ : ℝ) (out : List Token) : Prop :=
  ∃ p q : ℕ, N = p*q ∧ p ≠ q ∧ factor (width n) p ∧ factor (width n) q ∧
    ∃ l, f.Valid out l ∧ (1/2 + δ) * width n ≤ (l.countP fun g => g.2 == word (width n) p g.1 : ℕ)

namespace Machine
variable (M : Machine)

def winners (n t : ℕ) (ω : M.Coins) (f : Format (width n)) (δ : ℝ) :=
  (promise n).filter fun N => ∃ A, M.run ω t (M.start n N) = some A ∧
    Accurate n N f δ (A.flatMap Action.out)

def visits (n t : ℕ) (ω : M.Coins) (N r : ℕ) :=
  crosses (trace r ((M.run ω t (M.start n N)).getD []))

private def localInput (n r : ℕ) (b : Bool) (x : ℕ) : M.Tape := fun i =>
  if side r i = b then
    (if 0 ≤ i ∧ i < n then M.digit (x.testBit (if b then i.toNat-r else i.toNat))
      else M.blank,0)
  else (M.blank,0)

private def part (N r : ℕ) (b : Bool) := if b then N / 2^r else N % 2^r

private theorem localInput_eq (n r N : ℕ) (b : Bool) :
    M.localInput n r b (part N r b) = restrictTape r b (M.input n N) := by
  funext i
  simp only [localInput,restrictTape,input]
  by_cases hi : side r i = b
  · rw [ite_eq_left hi,ite_eq_left hi]
    by_cases h : 0 ≤ i ∧ i < n
    · rw [ite_eq_left h,ite_eq_left h]
      cases b with
      | false =>
        have hlt : ¬ (r:ℤ) ≤ i := of_decide_eq_false hi
        have hi' : i.toNat < r := by omega
        simp [part,Nat.testBit_mod_two_pow,hi']
      | true =>
        have hle : (r:ℤ) ≤ i := of_decide_eq_true hi
        have hi' : r ≤ i.toNat := by omega
        simp [part,Nat.testBit_div_two_pow,Nat.sub_add_cancel hi']
    · simp [h]
  · simp [hi]

/-- Choose only from genuine local replays. Unused transcripts have empty views. -/
private def recover (n r : ℕ) (ω : M.Coins) (last : Token → Bool) (b : Bool)
    (z : List (Option M.Q)) (x : ℕ) :=
  if h : ∃ v, Replay M ω r b last (M.localInput n r b x) (localHead r b (M.start n 0)) z v
  then h.choose else []

variable {M : Machine} {n N r k t : ℕ} {ω : M.Coins} {f : Format (width n)} {δ a : ℝ}

private theorem recover_eq {A : List (Action M.Q)} (r : ℕ) (last : Token → Bool) (b : Bool)
    (h : M.run ω t (M.start n N) = some A) :
    M.recover n r ω last b (script last (trace r A)) (part N r b) =
      view last (decide (side r ((n:ℤ)-1) = b)) (trace r A) := by
  have g := replay r b last h
  unfold recover
  rw [localInput_eq]
  split
  · exact Replay.unique (Exists.choose_spec ‹_›) g
  · exact False.elim (‹¬ ∃ _, _› ⟨_,g⟩)

private def short (n t : ℕ) (ω : M.Coins) (f : Format (width n)) (δ : ℝ) (r k : ℕ) :=
  (M.winners n t ω f δ).filter fun N => M.visits n t ω N r < k

private theorem cut_count (hm : 3 ≤ width n) (hr : width n ≤ r) (hr' : r ≤ width n + k)
    (hk : k ≤ width n) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hkδ : (k:ℝ) ≤ δ*width n) :
    (short n t ω f δ r k).card ≤ (scripts M.Q (width n) k).card *
      ⌊(2:ℝ)^(width n) * exp (-(δ^2/32)*width n)⌋₊ *
      (2^(width n) * 2^(k+1) + 2^r * 1) := by
  let m := width n
  let D (b : Bool) (z : List (Option M.Q)) (x : ℕ) :=
    candidates r δ (f.predict (M.recover n r ω f.last b z x))
  have hR : 0 < (2:ℕ)^r := by positivity
  refine two_lists (B := 2^(width n-1)) (U := 2^(width n)) _ _ (D true) (D false)
    (by positivity) hR ?_ ?_ ?_ ?_ ?_
  · rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [one_mul]; exact Nat.pow_le_pow_right (by decide) hr
  · intro z _ x _
    exact ⟨Nat.le_floor (candidates_bound r hδ hδ' _),fun _ hp => (mem_filter.mp hp).2.1.2.1⟩
  · intro z _ x _
    exact ⟨Nat.le_floor (candidates_bound r hδ hδ' _),fun _ hp => (mem_filter.mp hp).2.2.1⟩
  intro N hN
  obtain ⟨hw,hv⟩ := mem_filter.mp hN
  obtain ⟨hN,A,hA,p,q,he,_,hp,hq,l,hl,hs⟩ := mem_filter.mp hw
  let e := trace r A
  have hc : crosses e < k := by simpa [visits,hA,e] using hv
  have hg : f.Valid (printed e) l := by simpa [e] using hl
  have hz := script_size f.last e
  have hlen : l.length = width n := by simpa using hl.2.length_eq
  have hz' : script f.last e ∈ scripts M.Q (width n) k := by
    apply mem_scripts _ (hz.2.trans_le hc.le) hk
    rw [hz.1,hz.2,hg.1.ticks,hlen]
  refine ⟨_,hz',p,q,he,hq.2.2,?_⟩
  have hpc : Nat.Coprime p (2^r) := by
    apply Nat.prime_two.coprime_pow_of_not_dvd
    intro hd
    have hpe := (hp.1.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)
    have big : 4 ≤ (2:ℕ)^(width n-1) := Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega)
    have := hp.2.1; omega
  have hx : N / 2^r < (2:ℕ)^(width n) := by
    apply (Nat.div_lt_iff_lt_mul hR).2
    rw [← pow_add]
    refine (mem_Ico.mp (mem_filter.mp hN).1).2.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    unfold width at *; omega
  obtain ⟨d,hd⟩ := side_excess e (word (width n) p) true hg hs
    ((show (crosses e:ℝ) ≤ k by exact_mod_cast hc.le).trans hkδ)
  let b := if d then side r ((n:ℤ)-1) else !(side r ((n:ℤ)-1))
  have hb : decide (side r ((n:ℤ)-1) = b) = d := by
    unfold b; cases d <;> cases side r ((n:ℤ)-1) <;> decide
  have hin : p ∈ D b (script f.last e) (part N r b) := by
    unfold D e
    rw [recover_eq _ _ _ hA,hb]
    exact mem_filter.mpr ⟨mem_range.mpr hp.2.2,hp,hpc,hd⟩
  cases eb : b
  · rw [eb] at hin; exact Or.inr hin
  · rw [eb] at hin; exact Or.inl ⟨hx,hin⟩

private theorem cut_rate (hm : 3 ≤ width n) (hr : width n ≤ r) (hr' : r ≤ width n + k)
    (hk : k ≤ width n) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hkδ : (k:ℝ) ≤ δ*width n)
    (ha : 0 < a) (ha' : Fintype.card M.Q * exp (-a) ≤ δ^2/512)
    (hka : (a+1)*k ≤ (δ^2/256)*width n) :
    ((short n t ω f δ r k).card:ℝ) ≤
      3 * (2:ℝ)^(width n) * 2^(width n) * exp (-(δ^2/64)*width n) := by
  let m := width n
  have hc := cut_count (ω := ω) (t := t) (f := f) hm hr hr' hk hδ hδ' hkδ
  have hbr : (2:ℝ)^m * 2^(k+1) + 2^r * 1 ≤ 3 * 2^m * exp k := by
    have h₁ : (2:ℝ)^r ≤ 2^m * 2^k := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hr'
    have h₂ : (2:ℝ)^k ≤ exp k := by
      rw [← mul_one (k:ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    rw [pow_succ]
    linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^m)]
  have hL := Nat.floor_le (show 0 ≤ (2:ℝ)^m * exp (-(δ^2/32)*m) by positivity)
  have hJ := scripts_bound (Q := M.Q) (m := m) (k := k) ha
  let s := a*k + (2*m)*(Fintype.card M.Q * exp (-a))
  have he : s + -(δ^2/32)*m + k ≤ -(δ^2/64)*m := by
    change (a+1)*k ≤ (δ^2/256)*m at hka
    unfold s
    linarith only [hka, mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α := ℝ) m),
      mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) m)]
  apply (Nat.cast_le (α := ℝ) |>.mpr hc).trans
  push_cast
  calc
    _ ≤ exp s * (2^m * exp (-(δ^2/32)*m)) * (3 * 2^m * exp k) := by
      exact mul_le_mul (mul_le_mul hJ hL (by positivity) (by positivity)) hbr
        (by positivity) (by positivity)
    _ = 3 * (2:ℝ)^m * 2^m * exp (s + -(δ^2/32)*m + k) := by
      conv_rhs => rw [exp_add,exp_add s]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)

private theorem travel_bound (hm : 3 ≤ width n) (hk : k ≤ width n) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/2) (hkδ : (k:ℝ) ≤ δ*width n) (ha : 0 < a)
    (ha' : Fintype.card M.Q * exp (-a) ≤ δ^2/512)
    (hka : (a+1)*k ≤ (δ^2/256)*width n) (ht : t < k*k) :
    ((M.winners n t ω f δ).card:ℝ) ≤ (width n : ℝ) *
      (3 * (2:ℝ)^(width n) * 2^(width n) * exp (-(δ^2/64)*width n)) := by
  let cuts := Ico (width n) (width n+k)
  let E := 3 * (2:ℝ)^(width n) * 2^(width n) * exp (-(δ^2/64)*width n)
  have hc : cuts.card = k := by simp [cuts]
  have hs := fast_count cuts (M.winners n t ω f δ) (M.visits n t ω) (fun _ => t) k ⌊E⌋₊
  have hs' : (M.winners n t ω f δ).card ≤ k * ⌊E⌋₊ := by
    have hh := hs (fun N hN => by
      obtain ⟨A,hA,_⟩ := (mem_filter.mp hN).2
      simpa [visits,hA] using travel cuts hA)
      (fun r hr => by
        obtain ⟨hl,hr⟩ := mem_Ico.mp hr
        exact Nat.le_floor (cut_rate hm hl hr.le hk hδ hδ' hkδ ha ha' hka))
    simpa [hc,ht] using hh
  apply (Nat.cast_le (α := ℝ) |>.mpr hs').trans
  rw [Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hk) (Nat.floor_le (by unfold E; positivity))
    (by positivity) (by positivity)

private theorem absorb (hδ : 0 < δ) : ∀ᶠ m : ℕ in atTop,
    480000 * (m:ℝ)^3 ≤ exp ((δ^2/128)*m) := by
  have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.bound (show 0 < δ^2/512 by positivity))
  have hg := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < δ^2/512 by positivity)
  filter_upwards [he,hg.eventually (eventually_ge_atTop (log 480000)),eventually_ge_atTop 1]
    with m hl hb hm
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  change ‖log (m:ℝ)‖ ≤ _ * ‖(m:ℝ)‖ at hl
  rw [Real.norm_of_nonneg hpos.le,Real.norm_eq_abs] at hl
  change log 480000 ≤ δ^2/512*m at hb
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_exp,Nat.cast_ofNat]
  linarith only [hb,(le_abs_self _).trans hl]

/-- Uniformly in every fixed table of cell-local randomness and every prescribed
output convention. Constants do not depend on the order or addressing. -/
theorem deterministic_rate (M : Machine) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop, 0 < (promise n).card ∧
      ∀ (t : ℕ), (t:ℝ) ≤ c*n^2 → ∀ (ω : M.Coins) (f : Format (width n)),
        ((M.winners n t ω f δ).card:ℝ) ≤ (2:ℝ)^(-γ*n) * (promise n).card := by
  let a := 512 * ((Fintype.card M.Q:ℝ)+1) / δ^2
  have ha : 0 < a := by unfold a; positivity
  have ha' : Fintype.card M.Q * exp (-a) ≤ δ^2/512 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    calc
      _ ≤ δ^2/512 * a := by unfold a; field_simp; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp a]) (by positivity)
  let η := min δ (δ^2/256 / (a+1))
  have hη : 0 < η := by unfold η; positivity
  have hηδ : η ≤ δ := min_le_left _ _
  have hηa : η * (a+1) ≤ δ^2/256 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hlim := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hη
  refine ⟨η^2/32,δ^2/256,by positivity,by positivity,?_⟩
  filter_upwards [promise_density,width_lim.eventually (absorb hδ),
    width_lim.eventually (eventually_ge_atTop 3),
    width_lim.eventually (hlim.eventually (eventually_ge_atTop 2))] with n hd hab hm hh
  let m := width n
  have hd' : (2:ℝ)^m * 2^m ≤ 160000 * (m:ℝ)^2 * (promise n).card := by exact_mod_cast hd
  have hp : 0 < (promise n).card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hd
    exact (by positivity : (0:ℕ) < 2^(width n)*2^(width n)).not_ge hd
  refine ⟨hp,?_⟩
  intro t ht ω f
  let k := ⌊η*m⌋₊
  change 2 ≤ η*(m:ℝ) at hh
  have hk₀ : (k:ℝ) ≤ η*m := Nat.floor_le (by positivity)
  have hkδ := hk₀.trans (mul_le_mul_of_nonneg_right hηδ (Nat.cast_nonneg _))
  have hk : k ≤ m := by
    exact_mod_cast hkδ.trans (mul_le_of_le_one_left (by positivity) (by linarith : δ ≤ 1))
  have hka : (a+1)*k ≤ δ^2/256*m := by
    linarith only [mul_le_mul_of_nonneg_left hk₀ (by positivity : 0 ≤ a+1),
      mul_le_mul_of_nonneg_right hηa (Nat.cast_nonneg (α := ℝ) m)]
  have hn : (n:ℝ) ≤ 2*m := by
    exact_mod_cast (show n ≤ 2*m by unfold m width; omega)
  have htt : t < k*k := by
    have hl : η*m < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hkn : η*n ≤ 4*k := by linarith only [hl,hh,mul_le_mul_of_nonneg_left hn hη.le]
    have hlt : (t:ℝ) < k*k := by
      have hkpos : 0 < (k:ℝ) := by linarith
      linarith only [ht,pow_le_pow_left₀ (by positivity) hkn 2,sq_pos_of_pos hkpos]
    exact_mod_cast hlt
  apply (travel_bound hm hk hδ hδ' hkδ ha ha' hka htt).trans
  have hrate : exp (-(δ^2/128)*m) ≤ (2:ℝ)^(-(δ^2/256)*n) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),exp_le_exp]
    have hlog : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg δ),
      mul_le_mul_of_nonneg_right hlog (show 0 ≤ δ^2*n by positivity)]
  calc
    _ = (2:ℝ)^m * 2^m * (3*m*exp (-(δ^2/64)*m)) := by unfold m; ring
    _ ≤ (160000 * (m:ℝ)^2 * (promise n).card) * (3*m*exp (-(δ^2/64)*m)) :=
      mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = (480000 * (m:ℝ)^3) * exp (-(δ^2/64)*m) * (promise n).card := by ring
    _ ≤ exp ((δ^2/128)*m) * exp (-(δ^2/64)*m) * (promise n).card := by gcongr
    _ ≤ _ := by
      rw [← exp_add,show (δ^2/128)*m + -(δ^2/64)*m = -(δ^2/128)*m by ring]
      exact mul_le_mul_of_nonneg_right hrate (by positivity)

#print axioms deterministic_rate
end Machine
end TapeCrossings
