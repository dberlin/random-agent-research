module

public import AngularRootCompile

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
open Finset ChartGaussian.Moments.Mass.Taylor
open JetBall (zero has_zero)
set_option maxRecDepth 12000

/-- Subtract at full precision, before testing the sign or taking a norm. -/
def signedTicks (p : List ℤ) : Stream :=
  ⟨p.map (fun z => JetBall.fraction z (2^110)),zero⟩

lemma ticks_has (p : List ℤ) : (signedTicks p).Has (tick p) := by
  intro i
  simp only [Stream.get,signedTicks,List.getElem?_map,tick]
  cases p[i]? with
  | none => simp [has_zero]
  | some a =>
    simpa only [Ticks.den,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Option.map_some,
      Option.getD_some] using JetBall.has_fraction a (by decide : 0 < 2^110)

def fine (a : JetBall) := decide ((a.mid.natAbs+a.err)*10^22 ≤ JetBall.scale)

def passes (a : Stream) (p : List ℤ) :=
  let b := a.add (signedTicks p).neg
  fine b.tail && b.data.all fine

lemma fine_bound {a : JetBall} {x : ℝ} (h : a.Has x) (hf : fine a) : |x| ≤ 1/10^22 := by
  have h₀ : (a.mid.natAbs+a.err)*10^22 ≤ JetBall.scale := of_decide_eq_true hf
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h₀
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,Nat.cast_pow,Nat.cast_ofNat] at h₁
  have hb := (abs_add_le (a.mid:ℝ) ((JetBall.scale:ℝ)*x-a.mid)).trans (add_le_add le_rfl h)
  rw [add_sub_cancel,abs_mul,abs_of_pos JetBall.pos] at hb
  apply le_of_mul_le_mul_left _ JetBall.pos
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by norm_num : (0:ℝ) < 10^22)]
  exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans h₁

theorem close_of_passes {a : Stream} {f : Column} {p : List ℤ} (h : a.Has f)
    (hp : passes a p) : Close f p := by
  let b := a.add (signedTicks p).neg
  have pass : fine b.tail ∧ b.data.all fine := Bool.and_eq_true _ _ |>.mp hp
  have ok (i : ℕ) : fine (b.get i) := by
    unfold Stream.get
    cases he : b.data[i]? with
    | none => exact pass.1
    | some x => exact List.all_eq_true.mp pass.2 x (List.mem_of_getElem? he)
  have hc (i : ℕ) : |f i-tick p i| ≤ 1/10^22 := fine_bound ((h.sub (ticks_has p)) i) (ok i)
  exact (sum_le_sum (s := range 1161) (fun i _ => hc i)).trans (by norm_num)

theorem inputs_of_checks (h₁ : passes priceStream Ticks.price)
    (h₂ : passes partialStream Ticks.partialX) (h₃ : passes balanceStream Ticks.balance)
    (hc : proposal.Cones .initial 46 6.5 0.75) : AngularInputs 46 6.5 .initial :=
  inputs (close_of_passes price_has h₁) (close_of_passes partial_has h₂)
    (close_of_passes balance_has h₃) hc

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
