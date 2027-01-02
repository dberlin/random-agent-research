module

public import ExteriorConeControl

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Set BernsteinCone

def envFirst : Strip → Bool | .first => true | _ => false
def envHMin (s : Strip) : ℚ := if envFirst s then -1/1000 else 0
def envHMax : Strip → ℚ | .first => 85/100 | .second => 5/2 | .third => 9/2
def envSlope (s : Strip) : ℚ := if envFirst s then -2/1000 else 0

/-- Value rows include both endpoints; the derivative rows contain only the
scaled forward differences. Only strips II and III pay the tilt penalty. -/
def envCheck (s : Strip) (k : ℕ) (b : Box) (w : Witness) : Bool :=
  decide (0 < w.L ∧ w.L ≤ b.L ∧ w.Cm ≤ 0 ∧ 0 ≤ w.Cp ∧ 0 ≤ w.Cd ∧ 0 ≤ w.d) &&
  ((List.range (degree s+1)).all fun i =>
    decide (w.Bm ≤ b.b i ∧ b.B i ≤ w.Bp ∧ w.Cm ≤ b.cLo s i ∧ b.cHi s i ≤ w.Cp ∧
      envHMin s < b.hLo s i ∧ b.hHi s i < envHMax s ∧
      (if envFirst s then 0 < b.cLo s i else -w.d ≤ b.tilt s k i))) &&
  ((List.range (degree s)).all fun i =>
    decide (envSlope s < b.dh i ∧ envSlope s < b.dc i ∧ b.DC i ≤ w.Cd))

noncomputable section
open scoped Classical
variable {s : Strip} {n k : ℕ} {K T : ℝ} {φ : Fields} {b : Box} {w : Witness}

private lemma mean_bounds {D : ℕ} {f : ℕ → ℝ} {g : ℝ → ℝ} {lo hi : ℝ}
    (he : ∀ u (hu : u ∈ Icc (0:ℝ) 1), g u = (bernstein D u hu.1 hu.2).mean (fun i => f i.val))
    (h : ∀ i ≤ D, f i ∈ Icc lo hi) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : g u ∈ Icc lo hi := by
  rw [he u hu]
  let p := bernstein D u hu.1 hu.2
  have hm (i : Fin (D+1)) := h i.val (Nat.le_of_lt_succ i.isLt)
  exact ⟨(p.mean_const lo).symm.trans_le (p.mean_mono fun i => (hm i).1),
    (p.mean_mono fun i => (hm i).2).trans_eq (p.mean_const hi)⟩

private lemma tilt_control (hs : s.Covers n K) (cell : Cell s k K) (r : Realizes s n K φ b)
    (hg : |φ.g T| ≤ 0.00001) (i : ℕ) (hi : i ≤ degree s) :
    (b.tilt s k i : ℝ) ≤ n*regularA n K*(r.C i + φ.g T) - r.H i := by
  have hv : (b.vLo s i : ℝ) ≤ r.C i + φ.g T := by
    unfold Box.vLo
    push_cast
    linarith only [(r.c i hi).1, (abs_le.mp hg).1]
  have ha : 0 ≤ n*regularA n K := mul_nonneg (Nat.cast_nonneg _) hs.bounds.2.2.2.2.2.1
  have h := cell.regular hs
  unfold Box.tilt
  push_cast
  refine (min_le_right _ _).trans (sub_le_sub (le_trans ?_ (mul_le_mul_of_nonneg_left hv ha))
    (r.h i hi).2)
  rcases le_total 0 (b.vLo s i : ℝ) with hp | hm
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h.1 hp)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h.2 hm)

private lemma tilt_bound (hs : s.Covers n K) (cell : Cell s k K) (r : Realizes s n K φ b)
    (hg : |φ.g T| ≤ 0.00001) (hd : 0 ≤ (w.d : ℝ))
    (ht : ∀ i ≤ degree s, -w.d ≤ b.tilt s k i) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    |tiltPenalty (n*regularA n K) (fun v => φ.C v + φ.g T) φ.H u| ≤ w.d := by
  let p := bernstein (degree s) u hu.1 hu.2
  have h (i : Fin (degree s+1)) : -(w.d : ℝ) ≤ n*regularA n K*(r.C i.val + φ.g T) - r.H i.val := by
    have hi := Nat.le_of_lt_succ i.isLt
    exact le_trans (by exact_mod_cast ht i.val hi) (tilt_control hs cell r hg i.val hi)
  have hm := p.mean_mono h
  rw [Weights.mean_const,Weights.mean_sub,Weights.mean_mul,Weights.mean_add,Weights.mean_const,
    show p.mean (fun i => r.C i.val) = φ.C u from (r.cexact u hu).symm,
    show p.mean (fun i => r.H i.val) = φ.H u from (r.hexact u hu).symm] at hm
  unfold tiltPenalty
  apply abs_le.mpr
  have hn : min 0 (n*regularA n K*(φ.C u + φ.g T) - φ.H u) ≤ 0 := min_le_left _ _
  exact ⟨(le_min (neg_nonpos.mpr hd) hm).trans (le_mul_of_le_one_left hn hu.2),
    (mul_nonpos_of_nonneg_of_nonpos hu.1 hn).trans hd⟩

theorem env_sound (hs : s.Covers n K) (cell : Cell s k K) (r : Realizes s n K φ b)
    (hg : |φ.g T| ≤ 0.00001) (h : envCheck s k b w = true) :
    (w.L : ℝ)/3 ≤ centerPrice s n K ∧ Envelope s φ w.Bm w.Bp w.Cm w.Cp w.Cd ∧
    (s ≠ .first → ∀ u ∈ Icc (0:ℝ) 1,
      |tiltPenalty (n*regularA n K) (fun v => φ.C v + φ.g T) φ.H u| ≤ w.d) := by
  simp only [envCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,hL,hm,hp,hd,ht⟩,hv⟩,hslope⟩ := h
  have val (i : ℕ) (hi : i ≤ degree s) := hv i (Nat.lt_succ_of_le hi)
  have hD : 0 < degree s := by cases s <;> decide
  have he : (envSlope s : ℝ) = (if s = .first then -0.002 else 0) := by
    cases s <;> norm_num [envSlope,envFirst]
  refine ⟨(div_le_div_of_nonneg_right (show (w.L : ℝ) ≤ b.L by exact_mod_cast hL)
    (by norm_num : (0:ℝ) ≤ 3)).trans r.price, ⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · refine mean_bounds r.bexact fun i hi => ?_
    obtain ⟨hl,hu,_⟩ := val i hi
    exact ⟨le_trans (by exact_mod_cast hl) (r.bnd i hi).1,
      (r.bnd i hi).2.trans (by exact_mod_cast hu)⟩
  · refine mean_bounds r.cexact fun i hi => ?_
    obtain ⟨_,_,hl,hu,_⟩ := val i hi
    exact ⟨le_trans (by exact_mod_cast hl) (r.c i hi).1,
      (r.c i hi).2.trans (by exact_mod_cast hu)⟩
  · exact ⟨by exact_mod_cast hm,by exact_mod_cast hp,by exact_mod_cast hd⟩
  · intro hf u hu
    rw [r.cexact u hu]
    apply le_of_lt
    refine Weights.mean_pos _ fun i => ?_
    obtain ⟨_,_,_,_,_,_,hc⟩ := val i.val (Nat.le_of_lt_succ i.isLt)
    rw [ite_eq_left (show envFirst s = true by rw [hf]; rfl)] at hc
    exact lt_of_lt_of_le (by exact_mod_cast hc) (r.c i.val (Nat.le_of_lt_succ i.isLt)).1
  · refine mean_bounds r.hexact fun i hi => ?_
    obtain ⟨_,_,_,_,hl,hu,_⟩ := val i hi
    rw [show -(rightRow s).hNeg = (envHMin s : ℝ) by cases s <;> norm_num [rightRow,envHMin,envFirst],
      show (rightRow s).hMax = (envHMax s : ℝ) by cases s <;> norm_num [rightRow,envHMax]]
    exact ⟨le_trans (by exact_mod_cast hl.le) (r.h i hi).1,
      (r.h i hi).2.trans (by exact_mod_cast hu.le)⟩
  · let f := fun i : Fin (degree s) => (degree s : ℝ)*(r.H (i.val+1)-r.H i.val)
    obtain ⟨D,hD'⟩ := (Set.finite_range f).bddAbove
    refine ⟨max 0 D,le_max_left _ _,fun u hu => ⟨deriv φ.H u,?_,(r.hd u).hasDerivAt⟩⟩
    rw [← he]
    refine deriv_bernstein_bounds hD r.hd r.hexact (fun i hi => ⟨?_,?_⟩) hu
    · exact le_trans (by exact_mod_cast (hslope i hi).1.le) (r.dh i hi)
    · exact (hD' (Set.mem_range_self (f := f) ⟨i,hi⟩)).trans (le_max_right _ _)
  · intro u hu
    refine ⟨deriv φ.C u,?_,(r.cd u).hasDerivAt⟩
    rw [← he]
    refine deriv_bernstein_bounds hD r.cd r.cexact (fun i hi => ⟨?_,?_⟩) hu
    · exact le_trans (by exact_mod_cast (hslope i hi).2.1.le) (r.dc i hi).1
    · exact (r.dc i hi).2.trans (by exact_mod_cast (hslope i hi).2.2)
  · intro hf
    refine tilt_bound hs cell r hg (by exact_mod_cast ht) fun i hi => ?_
    obtain ⟨_,_,_,_,_,_,ht'⟩ := val i hi
    have hne : ¬envFirst s = true := by cases s <;> first | contradiction | decide
    rwa [ite_eq_right hne] at ht'

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
