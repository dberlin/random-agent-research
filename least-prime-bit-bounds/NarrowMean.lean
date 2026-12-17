module
public import NarrowSignal
public import NarrowWeights
public import NarrowMass

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real SieveModel
open scoped Classical

variable {m d e r : ℕ} {X Q H L U V : Finset ℕ} {f g : ℕ → ℝ}

private lemma avg_cross (hu : ∀ p ∈ U, Nat.Prime p) (hv : ∀ p ∈ V, Nat.Prime p)
    (hd : Disjoint U V) (hf : Period (periodOf U) f) (hg : Period (periodOf V) g) :
    avg (periodOf (U ∪ V)) (fun n => f n * g n) = avg (periodOf U) f * avg (periodOf V) g := by
  have hc : (periodOf U).Coprime (periodOf V) := Nat.Coprime.prod_left fun p hp =>
    coprime_product hv (hu p hp) (disjoint_left.mp hd hp)
  rw [show periodOf (U ∪ V) = periodOf U * periodOf V from prod_union hd]
  exact avg_mul (period_pos hu) (period_pos hv) hc hf hg

/-- Ordered pairs of distinct prime hits. -/
private def pairs (Q : Finset ℕ) (n : ℕ) := light Q n * (light Q n - 1)

private lemma pairs_avg (hq : ∀ p ∈ Q, Nat.Prime p) :
    0 ≤ avg (periodOf Q) (pairs Q) ∧ avg (periodOf Q) (pairs Q) ≤ harmonic Q * harmonic Q := by
  have eq : pairs Q = fun n => ∑ p ∈ Q, hit p n * light (Q.erase p) n := by
    funext n
    rw [pairs,show light Q n = ∑ p ∈ Q, hit p n from rfl,sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [← add_sum_erase Q (fun q => hit q n) hp]
    unfold light hit
    split <;> ring
  have h (p) (hp : p ∈ Q) : avg (periodOf Q) (fun n => hit p n * light (Q.erase p) n) =
      1/(p:ℝ) * harmonic (Q.erase p) := by
    rw [period_split hq hp (period_hit p) (light_period _),avg_hit (hq p hp).pos,
      light_avg (fun q h => hq q (mem_erase.mp h).2)]
  rw [eq,avg_sum _ _ (fun p n => hit p n * light (Q.erase p) n),sum_congr rfl h]
  constructor
  · unfold harmonic; positivity
  · unfold harmonic
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (erase_subset p Q) (by intros; positivity)) (by positivity)

private lemma avg_plus (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun n => f n + g n) = avg N f + avg N g := by rw [avg,sum_add_distrib,add_div]; rfl

private lemma avg_minus (N : ℕ) (f g : ℕ → ℝ) :
    avg N (fun n => f n - g n) = avg N f - avg N g := by rw [avg,sum_sub_distrib,sub_div]; rfl

/-- First average the polynomial on the two marked sets, independently of H. -/
private lemma high_avg (v : Layers m d e r X Q H L) (hh : ∀ p ∈ H, Nat.Prime p) (c : ℝ) :
    avg (periodOf (X ∪ Q ∪ H)) (high m r X Q H c) =
      (c - 1 + avg (periodOf Q) (pairs Q) / harmonic Q + harmonic X) *
        avg (periodOf H) (wgt m r H) + avg (periodOf H) (fun n => light H n * wgt m r H n) := by
  have hx (p) (hp : p ∈ X) := (v.dx p hp).1
  have hq (p) (hp : p ∈ Q) := (v.dq p hp).1
  have hu : ∀ p ∈ X ∪ Q, Nat.Prime p := fun p hp => (mem_union.mp hp).elim (hx p) (hq p)
  have hd : Disjoint (X ∪ Q) H := by
    rw [v.eqH]
    exact disjoint_left.mpr fun _ hp h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 hp
  have dx : periodOf X ∣ periodOf (X ∪ Q) := prod_dvd_prod_of_subset _ _ _ subset_union_left
  have dq : periodOf Q ∣ periodOf (X ∪ Q) := prod_dvd_prod_of_subset _ _ _ subset_union_right
  have px := (light_period X).mono dx
  have pq := (light_period Q).mono dq
  let A (n : ℕ) := c / harmonic X * light X n - 1 / harmonic Q * light Q n +
    1 / harmonic Q * pairs Q n + 1 / harmonic Q * (light X n * light Q n)
  have pa : Period (periodOf (X ∪ Q)) A := by
    intro x y h
    simp only [A,pairs,px h,pq h]
  have pp : Period (periodOf Q) (pairs Q) := by
    intro x y h
    simp only [pairs,light_period Q h]
  have ph : Period (periodOf H) (fun n => light H n * wgt m r H n) := fun _ _ h =>
    congrArg₂ (· * ·) (light_period H h) (wgt_period m r H h)
  have eq : high m r X Q H c = fun n => A n * wgt m r H n +
      1 / harmonic Q * (light Q n * (light H n * wgt m r H n)) := by
    funext n; unfold high A pairs; ring
  have ha : avg (periodOf (X ∪ Q)) A = c - 1 + avg (periodOf Q) (pairs Q) / harmonic Q +
      harmonic X := by
    unfold A
    rw [avg_plus,avg_plus,avg_minus,avg_smul,avg_smul,avg_smul,avg_smul,
      avg_extend (period_pos hx) (period_pos hu) dx (light_period X),
      avg_extend (period_pos hq) (period_pos hu) dq (light_period Q),
      avg_extend (period_pos hq) (period_pos hu) dq pp,
      avg_cross hx hq v.dj (light_period X) (light_period Q),light_avg hx,light_avg hq]
    have xp := v.xp
    have qp := v.qp
    field_simp
  rw [eq,avg_plus,avg_smul,avg_cross hu hh hd pa (wgt_period m r H),avg_cross hu hh hd pq ph,
    ha,avg_extend (period_pos hq) (period_pos hu) dq (light_period Q),light_avg hq,
    ← mul_assoc (1 / harmonic Q),one_div,inv_mul_cancel₀ v.qp.ne',one_mul]

/-- The collision and high-prime penalties have small total relative mean,
    so the exact centering coefficient stays between one half and one. -/
theorem high_mean (v : Layers m d e r X Q H L) :
    ∃ c : ℝ, 1/2 ≤ c ∧ c ≤ 1 ∧ avg (periodOf (X ∪ Q ∪ H)) (high m r X Q H c) = 0 := by
  have de : 1000 ≤ d := by
    have h : (1000:ℝ) ≤ e := by linarith only [v.hl,v.he]
    have : 1000 ≤ e := by exact_mod_cast h
    have := v.ed; omega
  have hs : H ⊆ primes d := by rw [v.eqH]; exact sdiff_subset.trans sdiff_subset
  have hh (p) (hp : p ∈ H) := (prime_set hs p hp).1
  have hr := v.rd
  have rm := v.rm
  have hd : (1000:ℝ) ≤ d := by exact_mod_cast de
  have hband (S) (hS : dyadic d S) : harmonic S ≤ 1/8 := by
    apply (G_bounds_explicit (by omega : 2 ≤ d) hS).2.2.trans
    rw [div_le_iff₀ (by positivity)]; linarith
  have hq := v.qp
  obtain ⟨p0,p1⟩ := pairs_avg (fun p hp => (v.dq p hp).1)
  have pc : avg (periodOf Q) (pairs Q) / harmonic Q ≤ 1/8 :=
    ((div_le_iff₀ hq).mpr p1).trans (hband Q v.dq)
  obtain ⟨hw,_,hc,_⟩ := wgt_bounds v.hl hs (by omega : 0 < r) (by omega) (by omega)
  let W := avg (periodOf H) (wgt m r H)
  let B := avg (periodOf H) (fun n => light H n * wgt m r H n)
  have wp : 0 < W := lt_of_lt_of_le (by linarith [G_ge hh]) hw
  have bp : 0 ≤ B := div_nonneg (sum_nonneg fun n _ => mul_nonneg (light_pos ..) (wgt_pos ..))
    (Nat.cast_nonneg _)
  have bc : B / W ≤ 1/4 := by
    have hd' : (d:ℝ)/r ≤ 1/100 := by
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < r by omega)) (by norm_num)]
      linarith [show 100*(d:ℝ) ≤ r by exact_mod_cast hr]
    have hm : (1000:ℝ) ≤ m := by exact_mod_cast (show 1000 ≤ m by omega)
    have ht : 1/(m:ℝ)^10 ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num)
      (hm.trans (le_self_pow₀ (by linarith) (by decide)))
    have he : 4*((d:ℝ)/r)^2 + 1/(m:ℝ)^10 ≤ 1/8 := by
      linarith only [pow_le_pow_left₀ (by positivity) hd' 2,ht]
    rw [div_le_iff₀ wp]
    apply hc.trans
    exact (mul_le_mul_of_nonneg_right he (zero_le_one.trans (G_ge hh))).trans (by unfold W; linarith only [hw])
  refine ⟨1 - avg (periodOf Q) (pairs Q) / harmonic Q - harmonic X - B/W,?_,?_,?_⟩
  · linarith only [pc,hband X v.dx,bc]
  · linarith only [div_nonneg p0 hq.le,v.xp,div_nonneg bp wp.le]
  · rw [high_avg v hh]
    change (_ : ℝ) * W + B = 0
    field_simp; ring

#print axioms high_mean
end LeastPrimeBitBounds.Narrow
