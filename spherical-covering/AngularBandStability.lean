module

public import AngularRootTensor

/-! Closed parameter intervals for the divided angular tests. The geometry is
always tested at the target parameter. The reference table need only fit at
an off-axis argument in its own chart, not at every new feasible point. -/

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss
open Real Set Exterior BernsteinCone AngularBands

namespace AngularBands.Data

variable {R : Band} {n : ℕ} {K β T x lo hi : ℝ} {p : Data}

/-- The domain of the divided tests, including both projection bounds. -/
structure Feasible (n : ℕ) (K T x : ℝ) : Prop where
  unit : T ∈ Icc (0:ℝ) 1
  interior : x^2 < n
  projection : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))
  quadratic : T ≤ 1-(√K-x)^2/(2*n)
  offAxis : x ≠ axis n K T

lemma Feasible.band (h : Feasible n K T x) : x ∈ SignedTangent.band n :=
  abs_lt.mp ((lt_sqrt (abs_nonneg x)).mpr (by rw [sq_abs]; exact h.interior))

/-- One common positive basis for all four fields. `k` may be the top of
just the current parameter cell. Lower enclosures suffice for D and W. -/
inductive BandControl (p : Data) (R : Band) (n : ℕ) (K β T x : ℝ) : Prop where
  | of_fit {ι : Type} [Fintype ι] (w : Weights ι) {d v z e : ι → ℝ}
      {k εd εw εn εe : ℝ} (hk : K ≤ k)
      (checked : ∀ i, Cone k R.row.av (100*R.row.aj)
        (d i-εd) (v i-εw) (|z i|+εn) (|e i|+εe))
      (hd : w.mean d-εd ≤ p.D n K T x) (hw : w.mean v-εw ≤ p.weight n K β x)
      (hz : |angularN n x-w.mean z| ≤ εn) (he : |p.E n K T x-w.mean e| ≤ εe)

/-- Split each charge into reference fit and variation. `W₀` can be the
reference weight itself or a reusable minorant. The two arguments may differ:
no implication between the two off-axis conditions is needed. -/
theorem BandControl.of_reference {ι : Type} [Fintype ι] (w : Weights ι)
    {d v z e : ι → ℝ} {q : Data} {k u y W₀ εd εw εn εe δk δd δw δn δe : ℝ}
    (checked : ∀ i, Cone (k+δk) R.row.av (100*R.row.aj)
      (d i-(εd+δd)) (v i-(εw+δw)) (|z i|+(εn+δn)) (|e i|+(εe+δe)))
    (hd : w.mean d-εd ≤ q.D n k u y) (hw : w.mean v-εw ≤ W₀)
    (hz : |angularN n y-w.mean z| ≤ εn) (he : |q.E n k u y-w.mean e| ≤ εe)
    (hk : K ≤ k+δk) (hD : q.D n k u y-δd ≤ p.D n K T x)
    (hW : W₀-δw ≤ p.weight n K β x) (hN : |angularN n x-angularN n y| ≤ δn)
    (hE : |p.E n K T x-q.E n k u y| ≤ δe) : p.BandControl R n K β T x := by
  refine .of_fit w hk checked (by linarith only [hd,hD]) (by linarith only [hw,hW]) ?_ ?_
  · exact (abs_sub_le _ _ _).trans ((add_le_add hN hz).trans_eq (add_comm _ _))
  exact (abs_sub_le _ _ _).trans ((add_le_add hE he).trans_eq (add_comm _ _))

/-- A covered interval can mix Bernstein cells with direct ray estimates
on the tails. Neither the polynomial proposal nor the beta cap need be fixed. -/
theorem cones_on_Icc {P : ℝ → Data} {B : ℝ → ℝ}
    (h : ∀ K ∈ Icc lo hi, ∀ hr : R.Covers n K, ∀ T x, Feasible n K T x →
      (P K).BandControl R n K (B K) T x ∨
        ∃ hb : (P K).Budgets n K, Nonempty ((P K).RayBounds hr hb (B K) T x)) :
    ∀ K ∈ Icc lo hi, R.Covers n K → (P K).Cones R n K (B K) := by
  intro K hK hr T ht x hx hp hq hn
  have hf : Feasible n K T x := ⟨ht,hx,hp,hq,hn⟩
  rcases h K hK hr T x hf with c | ⟨_,⟨b⟩⟩
  · cases c with
    | of_fit w hk checked hd hw hz he =>
      have hc := BernsteinCone.uniform w (by linarith only [hr.bounds.2.1] : 0 ≤ K)
        hk checked hd hw hz he
      exact ⟨hc.price_pos.le,by linarith only [hc.price],by linarith only [hc.auxiliary]⟩
  exact b.sound ht hf.band hn

end AngularBands.Data

namespace AngularRoot.Cell
open AngularBands.Data

variable {K T x u β lo hi : ℝ} {p : Data} {dt dx : ℕ} {a : Tables dt dx}

/-- Pull a target back into the reference chart, losing at most `|K-6.5|/16`
in T. Clipping by the old quadratic cap costs half this allowance. If the
clipped point is on the old axis, move down once more, keeping x fixed. -/
theorem reference_chart (hK : K ∈ Icc (6:ℝ) 7) (h : Feasible 46 K T x)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5) :
    ∃ u ∈ Icc (0:ℝ) 1, u ≤ T ∧ T-u ≤ |K-6.5|/16 ∧ x ≠ axis 46 6.5 u ∧
      ∃ b : Box, (x,u) ∈ b.rect ∧ b.Side x := by
  let cap := 1-(√6.5-x)^2/(2*46)
  let δ := |K-6.5|/32
  have hk : 2.4 ≤ √K := le_sqrt_of_sq_le (by linarith only [hK.1])
  have hk' : √K ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith only [hK.2]⟩
  have hr : 2.4 ≤ √6.5 := le_sqrt_of_sq_le (by norm_num)
  have hr' : √6.5 ≤ 3 := sqrt_le_iff.mpr (by norm_num)
  have hc : 0 < cap := by
    have hs : |√6.5-x| ≤ 6.5 := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2])
    unfold cap
    linarith only [sq_le_sq.mpr (hs.trans (le_abs_self _))]
  have hd : |√6.5-√K| * 4.8 ≤ |K-6.5| := by
    calc
      _ ≤ |√6.5-√K| * |√6.5+√K| := mul_le_mul_of_nonneg_left
        ((show 4.8 ≤ √6.5+√K by linarith only [hr,hk]).trans (le_abs_self _)) (abs_nonneg _)
      _ = _ := by rw [← abs_mul,mul_comm,← sq_sub_sq,sq_sqrt (by norm_num),
        sq_sqrt (by linarith only [hK.1]),abs_sub_comm]
  have hs : |(√6.5-x)^2-(√K-x)^2| ≤ |√6.5-√K| * 13 := by
    rw [sq_sub_sq,sub_sub_sub_cancel_right,mul_comm,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;>
      linarith only [hk,hk',hr,hr',hx.1,hx.2])) (abs_nonneg _)
  have hcap : T-cap ≤ δ := by
    have hp := h.quadratic
    norm_num only [Nat.cast_ofNat] at hp
    unfold cap δ
    linarith only [hp,(le_abs_self _).trans hs,hd,abs_nonneg (K-6.5)]
  have hδ : 0 ≤ δ := by unfold δ; positivity
  let v := min T cap
  have hv : v ∈ Icc (0:ℝ) 1 := ⟨le_min h.unit.1 hc.le,(min_le_left _ _).trans h.unit.2⟩
  have hv' : T-v ≤ δ := by
    rcases le_total T cap with ht|ht
    · simpa only [v,min_eq_left ht,sub_self] using hδ
    simpa only [v,min_eq_right ht] using hcap
  have step : ∃ u ∈ Icc (0:ℝ) 1, u ≤ v ∧ v-u ≤ δ ∧ x ≠ axis 46 6.5 u := by
    by_cases he : x = axis 46 6.5 v
    · have hne : K ≠ 6.5 := by
        intro e
        subst K
        apply h.offAxis
        have htv : v = T := min_eq_left (by simpa only [Nat.cast_ofNat] using h.quadratic)
        rwa [htv] at he
      have hx₀ : x ≠ 0 := by
        intro hz
        have hv₀ : v = 0 := by
          by_contra hvn
          have hpos : 0 < axis 46 6.5 v := by
            have hp : 0 < ((46:ℕ):ℝ)*regularA 46 6.5 := by norm_num [regularA]
            exact mul_pos (div_pos hp (by positivity)) (lt_of_le_of_ne hv.1 (Ne.symm hvn))
          exact hpos.ne (hz.symm.trans he)
        have ht₀ : T = 0 := le_antisymm ((min_le_iff.mp hv₀.le).resolve_right hc.not_ge) h.unit.1
        exact h.offAxis (by rw [ht₀,hz,axis,mul_zero])
      have hd₀ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
      have hd₁ : δ ≤ 1 := by
        have ha : |K-6.5| ≤ 0.5 := abs_le.mpr (by constructor <;> linarith [hK.1,hK.2])
        unfold δ
        linarith only [ha]
      have hm := mul_le_of_le_one_right hδ hv.2
      have hu : (1-δ)*v ≤ v := mul_le_of_le_one_left hv.1 (by linarith only [hδ])
      refine ⟨(1-δ)*v,⟨mul_nonneg (sub_nonneg.mpr hd₁) hv.1,hu.trans hv.2⟩,hu,
        by linarith only [hm],?_⟩
      rw [show axis 46 6.5 ((1-δ)*v) = (1-δ)*x by rw [he,axis,axis]; ring]
      exact fun e => (mul_ne_zero hd₀.ne' hx₀) (by linarith only [e])
    exact ⟨v,hv,le_rfl,by simpa using hδ,he⟩
  obtain ⟨u,hu,huv,hdu,hne⟩ := step
  refine ⟨u,hu,huv.trans (min_le_left _ _),?_,hne,Box.cover hu hx (huv.trans (min_le_right _ _))⟩
  unfold δ at hv' hdu
  linarith only [hv',hdu]

/-- Reuse the initial table without rounding its `9.8e-7` fit up to `9.9e-7`.
The finite expansion costs `1e-47` and the diagonal correction `1e-8`, so
`9e-9` is still available to change the divided fields. N and the strip
minorant do not move, and the original coefficient tests already use K = 7. -/
theorem Tables.bandControl (hf : a.Fits) (hc : ∀ b, a.Checked b)
    (hb : proposal.Budgets 46 6.5) (hr : Band.initial.Covers ((46:ℕ):ℝ) K)
    (hL : 0 < p.L) (hβ : 0.55 ≤ β) (hu : u ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5) (hne : x ≠ axis 46 6.5 u)
    {b : Box} (hbox : (x,u) ∈ b.rect) (hside : b.Side x)
    (hd : proposal.D 46 6.5 u x-9e-9 ≤ p.D 46 K T x)
    (he : |p.E 46 K T x-proposal.E 46 6.5 u x| ≤ 9e-9) :
    p.BandControl .initial 46 K β T x := by
  obtain ⟨s,hs,t,ht,ex,et⟩ := Box.coordinates hbox
  let w := (bernstein dt t ht.1 ht.2).tensor (bernstein dx s hs.1 hs.2)
  let C := Transform.controls dt dx b.top b.lo b.hi
  have mean (c) : w.mean (C c) = Transform.eval dt dx c u (x/3.5) := by
    rw [Transform.mean_controls dt dx b.top b.lo b.hi c ht hs,et,ex,Box.tAt,Box.xAt,mul_comm t]
    congr 1
    ring
  have test : ∀ i, Cone (6.5+0.5) Band.initial.row.av (100*Band.initial.row.aj)
      (C a.d i-(9.91e-7+9e-9)) (C (a.v b) i-(1e-6+0))
      (|C a.z i|+(1e-6+0)) (|C a.e i|+(9.91e-7+9e-9)) := by
    intro i
    have c := hc b i
    norm_num [C,Band.row] at c ⊢
    exact c
  obtain ⟨hd₀,he₀,hz,hw⟩ := hf u hu x hx hne
  obtain ⟨hd₁,he₁⟩ := OffAxis.finite hu hx hne
  obtain ⟨hd₂,he₂⟩ := correction hb hu hx hne
  have hK : K ∈ Icc (6:ℝ) 7 := hr.2.2
  refine BandControl.of_reference w (W₀ := minorant x) (y := x) test ?_ ?_ ?_ ?_
    (by linarith only [hK.2]) hd ?_ (by simp) he
  · rw [mean]
    linarith only [(abs_le.mp hd₀).1,(abs_le.mp hd₁.2.2.2.2).1,(abs_le.mp hd₂).1]
  · rw [mean,Box.minorant_eq hside]
    exact hw b
  · rw [mean]; exact hz
  · rw [mean]
    exact (abs_sub_le _ _ _).trans ((add_le_add he₂ ((abs_sub_le _ _ _).trans
      (add_le_add he₁.2.2.2.1 he₀))).trans (by norm_num))
  rw [sub_zero]
  have hv := w.mean_pos fun i => (hc b i).weight_pos
  change 0 < w.mean (fun i => C (a.v b) i-1e-6) at hv
  rw [Weights.mean_sub,Weights.mean_const,mean] at hv
  have hp := hv.trans_le (hw b)
  rw [← Box.minorant_eq hside] at hp
  unfold minorant at hp ⊢
  split_ifs at hp ⊢
  · exact p.mass_le_weight _ _ _ _
  have hband : x ∈ SignedTangent.band 46 := abs_lt.mp ((abs_le.mpr hx).trans_lt
    ((lt_sqrt (by norm_num)).mpr (by norm_num)))
  have hsqrt : 2.44 ≤ √K := le_sqrt_of_sq_le (by linarith only [hK.1])
  exact p.linear_le_weight hr hband hL hβ (by norm_num) hK.1 (by norm_num)
    (by linarith only [hsqrt]) hp.le

/-- Closed subinterval of the initial strip. Only the variation of the two
corrected quotients and the two tail ray certificates remain beyond the
reference table and normalization. In particular no target diagonal is divided by. -/
theorem Tables.cones_on_Icc {P : ℝ → Data} {B : ℝ → ℝ}
    (hf : a.Fits) (hc : ∀ b, a.Checked b) (hb : proposal.Budgets 46 6.5)
    (hl : 6 ≤ lo) (hh : hi ≤ 7) (hL : ∀ K ∈ Icc lo hi, 0 < (P K).L)
    (hβ : ∀ K ∈ Icc lo hi, 0.55 ≤ B K)
    (drift : ∀ K ∈ Icc lo hi, ∀ T x, Feasible 46 K T x → x ∈ Ioo (-3.5:ℝ) 3.5 →
      ∀ u ∈ Icc (0:ℝ) 1, u ≤ T → T-u ≤ |K-6.5|/16 → x ≠ axis 46 6.5 u →
      proposal.D 46 6.5 u x-9e-9 ≤ (P K).D 46 K T x ∧
      |(P K).E 46 K T x-proposal.E 46 6.5 u x| ≤ 9e-9)
    (tails : ∀ K ∈ Icc lo hi, ∀ hr : Band.initial.Covers ((46:ℕ):ℝ) K,
      ∀ T x, Feasible 46 K T x → (x ≤ -3.5 ∨ 3.5 ≤ x) →
      ∃ h : (P K).Budgets 46 K, Nonempty ((P K).RayBounds hr h (B K) T x)) :
    ∀ K ∈ Icc lo hi, (P K).Cones .initial 46 K (B K) := by
  have cov (K) (hK : K ∈ Icc lo hi) : Band.initial.Covers ((46:ℕ):ℝ) K :=
    ⟨by norm_num [Band.row],by norm_num [Band.row],hl.trans hK.1,hK.2.trans hh⟩
  suffices h : ∀ K ∈ Icc lo hi, Band.initial.Covers ((46:ℕ):ℝ) K →
      (P K).Cones .initial 46 K (B K) from fun K hK => h K hK (cov K hK)
  apply Data.cones_on_Icc
  intro K hK hr T x ht
  by_cases hx : x ∈ Ioo (-3.5:ℝ) 3.5
  · have hxc := Ioo_subset_Icc_self hx
    obtain ⟨u,hu,hut,hdu,hne,b,hbox,hside⟩ := reference_chart hr.2.2 ht hxc
    obtain ⟨hd,he⟩ := drift K hK T x ht hx u hu hut hdu hne
    exact Or.inl (Tables.bandControl hf hc hb hr (hL K hK) (hβ K hK) hu hxc hne hbox hside hd he)
  exact Or.inr (tails K hK hr T x ht (by simpa only [mem_Ioo,not_and_or,not_lt] using hx))

end AngularRoot.Cell
end SphericalCovering.AngularLoss
