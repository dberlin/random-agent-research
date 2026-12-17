module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
namespace Adjacent
namespace Layout

def height (s : ℕ) := s + Nat.clog 2 (64*(s+2))
def header (s : ℕ) := 2 * Nat.clog 2 s + Nat.clog 2 (height s + 1) + height s * (2*s+1)
def payload (s : ℕ) := 2 * s^6 * header s
def width (s : ℕ) := s^6*(2*s)+s^6*(2*s)
def literals (s m : ℕ) := (m+1)*width s
def gate (s m : ℕ) := 5*literals s m + m
def bank (s m : ℕ) := 4*literals s m
def body (s m : ℕ) := gate s m + bank s m*m + (2*m+1)*literals s m
def base (b s : ℕ) := payload s + body s (s^b)
def index (b N : ℕ) := Nat.findGreatest (fun s => base b s ≤ N) N
def groups (s N : ℕ) := Nat.findGreatest (fun m => payload s + body s m ≤ N) N
def parityWidth (s N : ℕ) := N - body s (groups s N)

theorem body_eq (s m : ℕ) : body s m = 24*(m+1)^2*s^7 + m := by
  unfold body gate bank literals width
  ring

theorem gate_eq (s m : ℕ) : gate s m = 20*(m+1)*s^7+m := by
  unfold gate literals width
  ring

theorem ge_groups (s m : ℕ) : m ≤ body s m := by rw [body_eq]; omega

theorem body_square {s : ℕ} (hs : 1 ≤ s) (m : ℕ) : m^2 ≤ body s m := by
  rw [body_eq]
  have h : 1 ≤ s^7 := Nat.one_le_pow _ _ hs
  calc
    _ ≤ (m+1)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 24*(m+1)^2 := by omega
    _ ≤ 24*(m+1)^2*s^7 := Nat.le_mul_of_pos_right _ h
    _ ≤ _ := Nat.le_add_right ..

theorem payload_le {s : ℕ} (hs : 2000 ≤ s) : payload s ≤ s^9 := by
  have clog (x : ℕ) : Nat.clog 2 x ≤ x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h : height s ≤ 130*s := by
    unfold height
    have := clog (64*(s+2))
    omega
  have q : header s ≤ 600*s^2 := by
    unfold header
    have h₁ := clog s
    have h₂ := clog (height s + 1)
    have h₃ := Nat.mul_le_mul_right (2*s+1) h
    nlinarith only [hs,h,h₁,h₂,h₃]
  unfold payload
  calc
    _ ≤ 2*s^6*(600*s^2) := Nat.mul_le_mul_left _ q
    _ = s^8*1200 := by ring
    _ ≤ s^8*s := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem base_strict {b : ℕ} (hb : 0 < b) : StrictMono (base b) := by
  intro s t h
  have he : height s ≤ height t :=
    Nat.add_le_add h.le (Nat.clog_mono_right _ (by omega))
  have hh : header s ≤ header t := by
    unfold header
    have h₁ := Nat.clog_mono_right 2 h.le
    have h₂ := Nat.clog_mono_right 2 (Nat.add_le_add_right he 1)
    gcongr
  have hp : payload s ≤ payload t := by unfold payload; gcongr
  have hpow : s^b < t^b := Nat.pow_lt_pow_left h hb.ne'
  unfold base
  rw [body_eq,body_eq]
  apply Nat.add_lt_add_of_le_of_lt hp
  apply Nat.add_lt_add_of_le_of_lt _ hpow
  gcongr

theorem index_fits {b N : ℕ} (hb : 0 < b) : base b (index b N) ≤ N := by
  apply Nat.findGreatest_spec (P := fun s => base b s ≤ N) (Nat.zero_le N)
  simp [base,body_eq,payload,zero_pow hb.ne']

theorem le_index {s b N : ℕ} (hb : 0 < b) (h : base b s ≤ N) : s ≤ index b N := by
  have le := (Nat.le_self_pow hb.ne' s).trans (ge_groups s (s^b))
  unfold base at h
  exact Nat.le_findGreatest (by omega) h

theorem index_base {b : ℕ} (hb : 0 < b) (s : ℕ) : index b (base b s) = s :=
  Nat.le_antisymm ((base_strict hb).le_iff_le.mp (index_fits hb)) (le_index hb le_rfl)

theorem index_interval {b N s : ℕ} (hb : 0 < b) :
    index b N = s ↔ base b s ≤ N ∧ N < base b (s+1) := by
  constructor
  · rintro rfl
    refine ⟨index_fits hb,lt_of_not_ge fun e => ?_⟩
    exact Nat.not_succ_le_self _ (le_index hb e)
  · rintro ⟨h,h'⟩
    have t := (base_strict hb).lt_iff_lt.mp (lt_of_le_of_lt (index_fits hb) h')
    exact Nat.le_antisymm (Nat.le_of_lt_succ t) (le_index hb h)

theorem groups_spec {b s N : ℕ} (h : base b s ≤ N) :
    s^b ≤ groups s N ∧ payload s + body s (groups s N) ≤ N ∧
      N < payload s + body s (groups s N + 1) := by
  unfold base at h
  have hle : s^b ≤ N := by have := ge_groups s (s^b); omega
  refine ⟨Nat.le_findGreatest hle h,
    Nat.findGreatest_spec (P := fun m => payload s + body s m ≤ N) hle h,lt_of_not_ge fun bad => ?_⟩
  have hm := ge_groups s (groups s N + 1)
  have t : groups s N + 1 ≤ groups s N := Nat.le_findGreatest (by omega) bad
  omega

theorem residual_bound {s m N : ℕ} (hs : 2000 ≤ s) (hm : 1 ≤ m)
    (hn : N < payload s + body s (m+1)) :
    (N - body s m) + gate s m ≤ m*s^10 := by
  have h7 := Nat.one_le_pow 7 s (by omega)
  have h79 : s^7 ≤ s^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 := Nat.mul_le_mul_left m h7
  have h2 := Nat.mul_le_mul_left m h79
  have h3 := Nat.le_mul_of_pos_left (s^7) hm
  have h4 := Nat.le_mul_of_pos_left (s^9) hm
  have upper : 2000*(m*s^9) ≤ m*s^10 := by
    calc
      _ ≤ s*(m*s^9) := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  have step : body s (m+1) = body s m + (48*m+72)*s^7 + 1 := by
    rw [body_eq,body_eq]; ring
  have hp := payload_le hs
  rw [step, Nat.add_mul, Nat.mul_assoc] at hn
  rw [gate_eq, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  omega

theorem base_bound {s : ℕ} (hs : 2000 ≤ s) (b : ℕ) : base b s ≤ s^(2*b+10) := by
  have h := Nat.one_le_pow b s (by omega)
  have h₁ : s^b+1 ≤ 2*s^b := by omega
  have h₂ : (s^b+1)^2 ≤ 4*(s^b)^2 := by
    calc
      _ ≤ (2*s^b)^2 := Nat.pow_le_pow_left h₁ _
      _ = _ := by ring
  have h₃ : s^7 ≤ s^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₄ : 1 ≤ s^9 := Nat.one_le_pow _ _ (by omega)
  let z := (s^b)^2*s^9
  have hz₁ : s^9 ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
  have hz₂ : s^b ≤ z := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ h₄)
  have hm : 24*(s^b+1)^2*s^7 ≤ 96*z := by
    calc
      _ ≤ 24*(4*(s^b)^2)*s^9 := by gcongr
      _ = _ := by unfold z; ring
  have eq : s^(2*b+10) = s*z := by
    unfold z
    rw [pow_add,Nat.mul_comm 2 b,pow_mul]
    ring
  unfold base
  rw [body_eq,eq]
  have hp := payload_le hs
  have m := Nat.mul_le_mul_right z hs
  omega

theorem exponent_bound {N m b s K : ℕ} {ε : ℝ} (he : 0 < ε) (hb : 10 ≤ (b : ℝ)*ε)
    (hs : 1 ≤ s) (hm : s^b ≤ m) (sq : m^2 ≤ N) (hk : K ≤ m*s^10) :
    (K : ℝ) ≤ (N : ℝ) ^ (1/2+ε) := by
  have ms : 1 ≤ m := (Nat.one_le_pow _ _ hs).trans hm
  have mn : m ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans sq
  have hn : 0 < (N : ℝ) := by exact_mod_cast (ms.trans mn : 1 ≤ N)
  have hm' : (m : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast sq)
  have hs' : (s : ℝ)^10 ≤ (N : ℝ)^ε := by
    calc
      _ = (s : ℝ)^((10 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (s : ℝ)^((b : ℝ)*ε) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs)
        (by norm_num; exact hb)
      _ = ((s : ℝ)^b)^ε := Real.rpow_natCast_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm.trans mn) he.le
  rw [Real.rpow_add hn]
  exact (show (K : ℝ) ≤ (m : ℝ)*(s : ℝ)^10 by exact_mod_cast hk).trans
    (mul_le_mul hm' hs' (by positivity) (by positivity))

/-- Every large physical length is used. The stage can be recovered on its
whole interval, not just along a subsequence of base lengths. -/
theorem layout_bound (ε : ℝ) (he : 0 < ε) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ N ≥ base b 2000,
      let s := index b N
      let m := groups s N
      let p := parityWidth s N
      2000 ≤ s ∧ s^b ≤ m ∧ payload s ≤ p ∧ p + body s m = N ∧
      N < (s+1)^(2*b+10) ∧ ((p + gate s m : ℕ) : ℝ) ≤ (N : ℝ)^(1/2+ε) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (10 / ε)
  let b := d+2
  have hb : 0 < b := by unfold b; omega
  have he' : 10 ≤ (b : ℝ)*ε := (div_le_iff₀ he).mp
    (hd.le.trans (by exact_mod_cast (show d ≤ b by unfold b; omega)))
  refine ⟨b,by unfold b; omega,fun N hN => ?_⟩
  let s := index b N
  have hs : 2000 ≤ s := le_index hb hN
  have hi : base b s ≤ N := index_fits hb
  obtain ⟨hm,hp,hnext⟩ := groups_spec hi
  have hg : 1 ≤ groups s N := (Nat.one_le_pow _ _ (by omega)).trans hm
  have hl := ((index_interval hb).mp (show index b N = s from rfl)).2
  have hu := lt_of_lt_of_le hl (base_bound (by omega) b)
  refine ⟨hs,hm,?_,?_,hu,?_⟩
  · change payload s ≤ N - body s (groups s N)
    omega
  · change N - body s (groups s N) + body s (groups s N) = N
    omega
  · exact exponent_bound he he' (by omega : 1 ≤ s) hm
      ((body_square (by omega : 1 ≤ s) _).trans (by omega)) (residual_bound hs hg hnext)

#print axioms layout_bound
#print axioms index_interval
#print axioms index_base
end Layout
end Adjacent
