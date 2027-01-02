module

public import ChartMiddleCoupledRows

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp.Ordinary
open ChartGaussian ChartGaussian.Moments ChartMiddle ChartMiddle.Cost ChartMiddle.Regular
open ChartMiddle.Coupled ChartQuotient ChartHighQuotient Finset

/-- The unsigned branch needs only the five ordinary rows. There is no
one-chamber subtraction or second copy of the moment ledger. -/
def active (m : ℕ) (p : Pattern) := m ≤ 41 ∧ 33+p.sum ≤ m ∧ (m+p.sum)%2 = 1
instance (m : ℕ) (p : Pattern) : Decidable (active m p) := by unfold active; infer_instance

def testRow (bank : Bank) (aModel : Model) (t : ℕ) :=
  let m := 40-t
  (patterns (8-t)).all fun p =>
    if active (m+1) p ∧ p.SortedGE then p.dedup.all fun e =>
      Compute.close (Compute.num bank aModel m false p e) (Compute.den aModel m) (bank (m+1) false p)
    else true

noncomputable section
variable {m d : ℕ} {p : Pattern} {a z c : ℝ} {F : Base} {v : Fin m → ℕ}
variable {b : Table} {A : Ball}

def Checked (b : Table) (A : Ball) := ∀ {m p}, active (m+1) p → p.SortedGE → (∀ x ∈ p, 0 < x) →
  ∀ {e}, e ∈ p → Close (num b A m false p e) (Coupled.den A m) (b (m+1) false p)

lemma checked {bank : Bank} {aModel : Model} (fits : Fits bank b) (ha : aModel.Fits A)
    (valid : ∀ t < 8, testRow bank aModel t = true) : Ordinary.Checked b A := by
  intro m p he hs hp e hm
  have hx := List.sum_pos p hp (List.ne_nil_of_mem hm)
  have hl : 40-m < 8 := by unfold active at he; omega
  have ht := valid (40-m) hl
  unfold testRow at ht
  dsimp only at ht
  rw [show 40-(40-m) = m by unfold active at he; omega] at ht
  have hk := List.all_eq_true.mp ht p (patterns_mem hp (by unfold active at he; omega))
  rw [ite_eq_left ⟨he,hs⟩] at hk
  exact Compute.close_sound (Compute.num_fits fits ha _) (Compute.den_fits ha _) (fits ..)
    (List.all_eq_true.mp hk e (List.mem_dedup.mpr hm))

def Seeds (b : Table) (F : Base) (z a c : ℝ) := ∀ m, active m [] →
  (b m false []).Has z (c*F (1-a) a m false)

private lemma short (hs : Shape v p) (he : p.sum ≤ m) : p.length ≤ m := by
  have hh : p.length ≤ p.sum := by
    have hp := hs.positive
    clear hs he
    induction p with
    | nil => exact le_rfl
    | cons e p ih =>
      have h₁ := hp e List.mem_cons_self
      have h₂ := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.length_cons,List.sum_cons]; omega
  exact hh.trans he

private lemma iter (ok : Ordinary.Checked b A) (hz : |z| ≤ 1) (ha : A.Has z a) (h₀ : 0 ≤ a) (h₁ : a < 1)
    (hb : Seeds b F z a c) (hs : Shape v p) (hp : p.SortedGE) (he : active m p) (hd : p.sum ≤ d) :
    (b m false p).Has z (c*iterate F (1-a) a d m false v) := by
  induction d generalizing m p with
  | zero =>
    have hh : p = [] := by by_contra hh; exact (List.sum_pos p hs.positive hh).not_ge hd
    subst p
    exact hb m he
  | succ d ih =>
    cases m with
    | zero => unfold active at he; omega
    | succ m =>
      rw [iterate,step]
      by_cases h : ∃ i, v i ≠ 0
      · let i := pivot v h
        let q := Moments.down v i
        have hi : v i ≠ 0 := pivot_ne _ _
        have hq : Shape q (drop p (v i)) := drop_shape hs hi
        have ht : (drop p (v i)).sum + 1 = p.sum := by
          rw [← sum_eq hs,← sum_eq hq]; exact down_sum hi
        let T := iterate F (1-a) a d
        let f := src b m false (drop p (v i))
        have source (l : Fin (m+1)) : (f (q l)).Has z (c*sourceOf T false q l) := by
          unfold f src sourceOf
          split
          · next hl =>
            have hm : active m (drop p (v i)) := by unfold active at *; omega
            rw [mul_sub]
            apply (ih (hq.omit hl) (sorted _) hm (by omega)).sub
            simpa only [Bool.false_eq_true,ite_false,mul_zero] using Ball.scalar_has z 0
          · next hl =>
            have hq' := drop_shape hq hl
            have hh : (drop (drop p (v i)) (q l)).sum + 1 = (drop p (v i)).sum := by
              rw [← sum_eq hq,← sum_eq hq']; exact down_sum hl
            have hm : active (m+1) (drop (drop p (v i)) (q l)) := by unfold active at *; omega
            rw [mul_left_comm]
            exact (Ball.scalar_has _ _).mul (ih hq' (sorted _) hm (by omega)) hz
        have hs₁ := source i
        rw [show q i = v i-1 by simp [q,Moments.down]] at hs₁
        have hs₂ := total_has hq (short hq (by unfold active at *; omega)) source
        have hB := (Ball.scalar_has z 1).add ((Ball.scalar_has z m).mul ha hz)
        have hD := ((Ball.scalar_has z 1).sub ha).mul hB hz
        have hN := (hB.mul hs₁ hz).sub (ha.mul hs₂ hz)
        have hh := (ok he hp hs.positive (hs.mem hi)).sound hz hN hD
        rw [dite_eq_left h]
        convert hh using 1
        rw [← mul_sum,show 1-a+(m+1:ℝ)*a = 1+m*a by ring]
        have h₁' : 0 < 1-a := by linarith
        have h₂' : 0 < 1+(m:ℝ)*a := by positivity
        dsimp only [i,T,q]
        field_simp
      · rw [dite_eq_right h]
        obtain rfl := hs.empty h
        exact hb _ he

theorem checked_octic (ok : Ordinary.Checked b A) (hz : |z| ≤ 1) (ha : A.Has z a) (h₀ : 0 ≤ a) (h₁ : a < 1)
    (hb : Seeds b F z a c) {v : Fin 41 → ℕ} (hs : Shape v p) (hp : p.SortedGE) (hd : p.sum = 8) :
    (b 41 false p).Has z (c*Moments.positive F (1-a) a v) := by
  rw [Moments.positive,ite_eq_right (sub_pos.mpr h₁).ne',evaluate,sum_eq hs]
  exact iter ok hz ha h₀ h₁ hb hs hp (by unfold active; rw [hd]; decide) le_rfl

end
end SphericalCovering.ChartEarly.Sharp.Ordinary
