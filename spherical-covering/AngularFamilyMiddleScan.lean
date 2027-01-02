module

public import AngularFamilyMiddlePack
public import AngularRootIntegerScan

/-! Each parameter packet yields one lower price and one absolute auxiliary
envelope per tensor index. Whole rows can be checked independently. -/

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
open IntegerMatrix BernsteinCone Finset

namespace Chart

def radial (b : Chart) (dr : ℕ) := Basis.matrix dr 0 b.num b.cap
def spatial (b : Chart) (dx : ℕ) := Basis.matrix dx b.lo b.hi 4

theorem validR (b : Chart) (dr : ℕ) : (b.radial dr).Valid dr 0 b.top := by
  have h : 0 < b.cap := by cases b <;> decide
  simpa only [radial,top,Int.cast_zero,zero_div] using Basis.matrix_valid dr 0 b.num h

theorem validX (b : Chart) (dx : ℕ) : (b.spatial dx).Valid dx ((b.lo:ℝ)/4) ((b.hi:ℝ)/4) := by
  simpa only [spatial,Nat.cast_ofNat] using Basis.matrix_valid dx b.lo b.hi (by decide : 0 < 4)

end Chart

/-- Margin on both divided fields, rounded outwards at the control scale. -/
def charge (s : ℤ) : ℤ := (s+31)/32

def scanRow (X : Basis) (dx nd ne : ℕ) (s : ℤ) (D E : Plane) (W N u : List ℤ) :=
  let d := (row X D u).map (fun c => Pack.low nd c - charge s)
  let e := (row X E u).map (fun c => Pack.mass ne c + charge s)
  IntegerScan.scan 0 dx s [d] [e] W N

def batch (R X : Basis) (dx : ℕ) (d e : Powers) (v n : List ℤ) (first count : ℕ) :=
  let D := Pack.pack d
  let E := Pack.pack e
  let W := apply₁ R X v
  let N := apply₁ R X n
  let s := IntegerMatrix.scale R X (2^64)
  ((R.rows.drop first).take count).all (scanRow X dx d.length e.length s D E W N)

def scan (dr dx : ℕ) (d e : Powers) (n pos neg : List ℤ) (b : Chart) (first count : ℕ) :=
  batch (b.radial dr) (b.spatial dx) dx d e (if b = .positive then pos else neg) n first count

abbrev Index (dr dx : ℕ) := Fin (dr+1) × Fin (dx+1)

noncomputable def ctrl (dr dx : ℕ) (b : Chart) (p : Plane) :=
  Transform.controls dr dx b.top ((b.lo:ℝ)/4) ((b.hi:ℝ)/4) (coeff₂ (2^64) p)

noncomputable def signed (dr dx : ℕ) (b : Chart) (p : Powers) (z : ℝ) (i : Index dr dx) :=
  ∑ l ∈ range p.length, z^l * ctrl dr dx b (p[l]?.getD []) i

/-- The E perturbation is allowed to be the *actual* approximation residual.
It is shared by all indices and is not charged a second time in the mixture. -/
def Slice (dr dx : ℕ) (d e : Powers) (n pos neg : List ℤ) (b : Chart) (first count : ℕ) : Prop :=
  ∀ i : Index dr dx, first ≤ i.1.val → i.1.val < first+count → ∀ z ε : ℝ, |z| ≤ 1 → |ε| ≤ 0.025 →
    Cone 7 500 18 (signed dr dx b d z i - 0.025 - 1e-6)
      (ctrl dr dx b [if b = .positive then pos else neg] i - 1e-6)
      (|ctrl dr dx b [n] i| + 1e-6) (|signed dr dx b e z i + ε| + 1e-6)

variable {dr dx first count more : ℕ} {d e : Powers} {n pos neg : List ℤ} {b : Chart}

lemma Slice.join (h : Slice dr dx d e n pos neg b first count)
    (h' : Slice dr dx d e n pos neg b (first+count) more) :
    Slice dr dx d e n pos neg b first (count+more) := by
  intro i hi hi'
  rcases lt_or_ge i.1.val (first+count) with h₁|h₁
  · exact h i hi h₁
  exact h' i h₁ (by omega)

private lemma row_at (X : Basis) (p : Plane) (u : List ℤ) (f : ℤ → ℤ) {j : ℕ}
    (h : j < X.rows.length) :
    ((row X p u).map f)[j]?.getD 0 = f (Pack.cell u (X.rows[j]?.getD []) p) := by
  rw [row,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

private lemma charge_le {s : ℤ} (hs : 0 < s) : (0.025:ℝ) ≤ (charge s:ℝ)/s := by
  have h : s ≤ 32*charge s := by unfold charge; omega
  have h' : (s:ℝ) ≤ 32*charge s := by exact_mod_cast h
  rw [le_div_iff₀ (by exact_mod_cast hs : 0 < (s:ℝ))]
  linarith only [h',show 0 < (s:ℝ) by exact_mod_cast hs]

private lemma to_ctrl {R X : Basis} (hr : R.Valid dr 0 b.top)
    (hx : X.Valid dx ((b.lo:ℝ)/4) ((b.hi:ℝ)/4)) (i : Index dr dx) (p : Powers) (z : ℝ) :
    Pack.value (R.rows[i.1.val]?.getD []) (X.rows[i.2.val]?.getD []) p z / IntegerMatrix.scale R X (2^64) =
      signed dr dx b p z i := by
  have h₁ : i.1.val < R.rows.length := hr.length.symm ▸ i.1.isLt
  have h₂ : i.2.val < X.rows.length := hx.length.symm ▸ i.2.isLt
  rw [Pack.value,Finset.sum_div,signed]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_div_assoc,ctrl,← apply₂_eq hr hx,apply₂,List.getElem?_map,List.getElem?_eq_getElem h₁,
    Option.map_some,Option.getD_some,Option.getD_some,row,List.getElem?_map,List.getElem?_eq_getElem h₂]
  rfl

private lemma in_batch {l : Plane} {f : List ℤ → Bool} {i : ℕ}
    (h : ((l.drop first).take count).all f) (h₁ : first ≤ i) (h₂ : i < first+count)
    (hi : i < l.length) : f (l[i]?.getD []) := by
  have he : ((l.drop first).take count)[i-first]? = l[i]? := by
    rw [List.getElem?_take_of_lt (by omega : i-first < count),List.getElem?_drop,
      Nat.add_sub_of_le h₁]
  rw [List.getElem?_eq_getElem hi] at he ⊢
  exact List.all_eq_true.mp h _ (List.mem_of_getElem? he)

set_option maxHeartbeats 800000 in
theorem scan_sound (hd : Pack.small d) (he : Pack.small e)
    (hs : Pack.safe (b.radial dr) (b.spatial dx) dr dx)
    (h : scan dr dx d e n pos neg b first count) : Slice dr dx d e n pos neg b first count := by
  intro i hi hi' z ε hz hε
  let R := b.radial dr
  let X := b.spatial dx
  let s := IntegerMatrix.scale R X (2^64)
  let u := R.rows[i.1.val]?.getD []
  let x := X.rows[i.2.val]?.getD []
  let v := if b = .positive then pos else neg
  have hr := b.validR dr
  have hx := b.validX dx
  have hir : i.1.val < R.rows.length := hr.length.symm ▸ i.1.isLt
  have hix : i.2.val < X.rows.length := hx.length.symm ▸ i.2.isLt
  have hu : u ∈ R.rows := by simp only [u,List.getElem?_eq_getElem hir,Option.getD_some,List.getElem_mem]
  have hv : x ∈ X.rows := by simp only [x,List.getElem?_eq_getElem hix,Option.getD_some,List.getElem_mem]
  have hour := hr.width i.1 (Nat.le_of_lt_succ i.1.isLt)
  have hox := hx.width i.2 (Nat.le_of_lt_succ i.2.isLt)
  have hp : 0 < s := IntegerMatrix.scale_pos hr hx (by decide)
  have hp' : 0 < (s:ℝ) := by exact_mod_cast hp
  have ha := (Pack.bounds hs hd hu hv hour hox hz).1
  have hb := (Pack.bounds hs he hu hv hour hox hz).2
  have hrow : scanRow X dx d.length e.length s (Pack.pack d) (Pack.pack e)
      (apply₁ R X v) (apply₁ R X n) u := in_batch h hi hi' hir
  unfold scanRow at hrow
  have hc := IntegerScan.sound hp hrow (le_refl 0) (Nat.le_of_lt_succ i.2.isLt)
  simp only [List.getElem?_cons_zero,Option.getD_some,row_at _ _ _ _ hix] at hc
  rw [Int.cast_sub,Int.cast_add,sub_div,add_div] at hc
  have hchg := charge_le hp
  rw [← to_ctrl hr hx,← to_ctrl hr hx]
  change Cone _ _ _ _ (Transform.controls dr dx _ _ _ (coeff₁ (2^64) v) i - _) (|Transform.controls dr dx _ _ _ (coeff₁ (2^64) n) i| + _) _
  rw [← apply₁_eq hr hx,← apply₁_eq hr hx]
  refine hc.widen (by norm_num) le_rfl ?_ le_rfl ?_ ?_
  · exact sub_le_sub (sub_le_sub (div_le_div_of_nonneg_right ha hp'.le) hchg) le_rfl
  · rw [abs_of_nonneg (by positivity)]
  rw [abs_of_nonneg (by positivity)]
  refine add_le_add (le_trans ((abs_add_le _ _).trans (add_le_add ?_ (hε.trans hchg))) (le_abs_self _)) le_rfl
  rw [abs_div,abs_of_pos hp']
  exact div_le_div_of_nonneg_right hb hp'.le

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Mid
