module
public import FoolProofParams
public import FoolProofOracle

@[expose] public section
noncomputable section
namespace Oracle.PH
namespace Fool
open Finset

/-- Hatami–Hoza's first-witness argument in a weighted discrepancy form.
The three factors are respectively the two copies of the witness expansion
and the count of satisfied children used to bound the pointwise error. -/
theorem fool_joint {n l w d u K : ℕ} {G : Fin l → Cube n} (hn : n ≤ 2^u) (hw : w ≤ 2^u)
    (hk : degree d u ≤ K) (he : Exact K G) :
    Control G w d 3 u (reserve u) (fun _ => 1) := by
  induction d generalizing u with
  | zero =>
    intro f hf z hz
    obtain ⟨_,s,hs,ht⟩ := hz.mul hf.weight
    simp only [mul_one,he s (hs.trans hk) _ ht,abs_zero]
    exact (reserve_pos _).le
  | succ d ih =>
    intro f hf z hz
    obtain ⟨s,hs,hg,rfl⟩ := hf.flatten
    have hcap : s.card ≤ 2^(u+2) := by
      rw [pow_add]
      exact hs.trans (by omega)
    let m := cutoff d u
    let v := overhead u m
    have hv : u ≤ v := by unfold v overhead; omega
    have hc := ih (u := v) (hn.trans (Nat.pow_le_pow_right (by decide) hv))
      (hw.trans (Nat.pow_le_pow_right (by decide) hv)) hk
    have hc' : Control G w d 3 (u+m+m) (reserve v) (fun _ => 1) := by
      intro g h z hz
      obtain ⟨hb,a,ha,hh⟩ := hz
      exact hc _ h _ ⟨hb,a,ha.trans (by unfold v overhead; omega),hh⟩
    have ht (g : Test n) (_ : g ∈ s) :
        tail m (val (nor (before s g))) ≤ reserve (8*(u+2)) := by
      apply scaled_lmn (u := u) (d := d) (w := 2^(u+2)) le_rfl
      refine ⟨before s g,(card_filter_le ..).trans hcap,fun a ha => ?_,rfl⟩
      have mono {a : Test n} {r : ℕ} (h : Form w r a) : Form (2^(u+2)) r a := by
        induction r generalizing a with
        | zero => exact h
        | succ r hi =>
          obtain ⟨Z,hZ,hf,rfl⟩ := h
          exact ⟨Z,hZ.trans (hw.trans (Nat.pow_le_pow_right (by decide) (by omega))),
            fun b hb => hi (hf b hb),rfl⟩
      exact mono (hg a (mem_filter.mp ha).1)
    simp only [mul_one]
    exact (control_gate (m := m) s hg hc' ht hz).trans (gate_budget hcap (terms_bound hn m))

end Fool
open Fool

/-- Explicit independence threshold; the degree depends only on depth and u. -/
theorem fooling_finite {n bits d u K : ℕ} {G : ℕ → Tape} {f : Predicate}
    (hn : n ≤ 2^u) (hk : degree (2*d) (3*u) ≤ K) (hG : Wise n K bits G)
    (hl : localTo n f) (hf : AC (2^(2*u)) d f) :
    |empirical bits G f - prob n f| ≤ reserve (3*u) := by
  rw [empirical_cube n bits G f hl,prob_cube]
  have hh := fool_joint (w := 2^(2*u)) (hn.trans (Nat.pow_le_pow_right (by decide) (show u ≤ 3*u by omega)))
    (Nat.pow_le_pow_right (by decide) (by omega)) hk (wise_exact hG)
  have h := hh _ (Joint.single (ac_form n (by positivity) hf)).pad.pad _ (weight_one _)
  simpa only [one_mul,mul_one,disc] using h

theorem fooling_estimate : FoolingEstimate := by
  intro d
  obtain ⟨c,N,hN⟩ := degree_poly (2*d) ((Poly.const 3).mul Poly.id)
  exact ⟨c,N,fun u hu n hn bits G hG f hl hf => fooling_finite hn (hN u hu) hG hl hf⟩

#print axioms fooling_finite
#print axioms fooling_estimate
end Oracle.PH
