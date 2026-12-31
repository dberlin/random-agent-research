module
public import GaussFamilyHeader

@[expose] public section
namespace ThresholdCounting.Normal.Family
open Counted Finset ProductPanel
noncomputable section

private def band (X c : ℕ) := X * (3*X+c+opB X)

private lemma step {α : Type} {l : List α} {p : α → Counted ℕ} {X c : ℕ}
    (hl : l.length ≤ X) (hp : ∀ x, (p x).cost ≤ 3*X+c ∧ (p x).val ≤ X) :
    (cmaxM p l).cost ≤ band X c ∧ (cmaxM p l).val ≤ X := by
  refine ⟨(cmaxM_cost p l (G:=X) (c:=3*X+c) (fun x _ => (hp x).1)
    (fun x _ => (hp x).2.trans (le_two_pow_self X))).trans (Nat.mul_le_mul_right _ hl),?_⟩
  rw [cmaxM_val]
  refine foldr_max_le fun y hy => ?_
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact (hp x).2

private def exponentScan (X : ℕ) := X*(1+opB X)

private lemma mono {I : Type} (m : Monomial I) {X : ℕ} (hl : m.powers.length ≤ X)
    (hd : m.degree ≤ X) :
    let t := csumN (fun z : I × ℕ => do tick 1; pure z.2) m.powers
    t.cost ≤ exponentScan X ∧ t.val ≤ X := by
  constructor
  · refine (csumN_cost _ _ (c:=1) (G:=X) (fun _ _ => by simp only [bind_cost,tick_cost,pure_cost,Nat.add_zero,le_refl]) ?_).trans
      (Nat.mul_le_mul_right _ hl)
    exact hd.trans (le_two_pow_self _)
  · rw [csumN_val]; exact hd

private lemma sum_poly {X r t w o : ℕ} (big : 2 ≤ X)
    (hr : r ≤ X^23) (ht : t ≤ X^19) (hw : w ≤ X^20) (ho : o ≤ X^8) :
    w + (r + (o + (t + (o + 0)))) ≤ X^64 := by
  have base : Fact (2 ≤ X) := ⟨big⟩
  have unit : Fact (1 ≤ (1 : ℕ)) := ⟨le_rfl⟩
  have pr : Pw X 1 r 23 0 := ⟨by simpa only [pow_zero,mul_one] using hr⟩
  have pt : Pw X 1 t 19 0 := ⟨by simpa only [pow_zero,mul_one] using ht⟩
  have pw : Pw X 1 w 20 0 := ⟨by simpa only [pow_zero,mul_one] using hw⟩
  have po : Pw X 1 o 8 0 := ⟨by simpa only [pow_zero,mul_one] using ho⟩
  exact Pw.bound1 X _ big (by decide)

private lemma band_poly {X z e : ℕ} (big : 2 ≤ X) (ho : opB X ≤ X^8)
    (hz : z ≤ X^e) (he : 8 ≤ e) : band X z ≤ X^(e+3) := by
  have one : 1 ≤ X := by omega
  have three : 3 ≤ X^2 := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left big 2)
  have left : 3*X ≤ X^e := (Nat.mul_le_mul_right X three).trans
    ((pow_succ X 2).symm.le.trans (Nat.pow_le_pow_right one (by omega)))
  have right := ho.trans (Nat.pow_le_pow_right one he)
  unfold band
  rw [show e+3 = e+2+1 from rfl,pow_succ,pow_add X e,Nat.mul_comm X]
  refine Nat.mul_le_mul_right X ?_
  exact (show 3*X+z+opB X ≤ X^e*3 by omega).trans (Nat.mul_le_mul_left _ three)

private lemma scan_poly {X : ℕ} (big : 2 ≤ X) :
    X*(1+FamilySetup.work X) + (band X (X*(1+FamilySetup.work X)) + (opB X +
      (band X (band X (band X (exponentScan X))) + (opB X + 0)))) ≤ X^64 := by
  have base : Fact (2 ≤ X) := ⟨big⟩
  have unit : Fact (1 ≤ (1 : ℕ)) := ⟨le_rfl⟩
  have px : Pw X 1 X 1 0 := ⟨by simp⟩
  have ho : opB X ≤ X^8 := Pw.bound1 X _ big (by decide)
  have hw : X*(1+FamilySetup.work X) ≤ X^20 := Pw.bound1 X _ big (by decide)
  have ht : exponentScan X ≤ X^10 := by
    unfold exponentScan
    exact Pw.bound1 X _ big (by decide)
  have h₁ := band_poly big ho ht (by decide)
  have h₂ := band_poly big ho h₁ (by decide)
  exact sum_poly big (band_poly big ho hw (by decide)) (band_poly big ho h₂ (by decide)) hw ho

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  {io : Order I} (fo : Order F) {ko : ∀ i, Order (K i)} {js : ∀ i k, Order (J i k)}
  {f : ∀ i k, J i k → Monomial I} {a : ∀ i, K i → ℚ} {ε : ℚ} {X : ℕ}

omit [∀ i k, DecidableEq (J i k)] [∀ i, DecidableEq (K i)] [DecidableEq I] [DecidableEq F] in
lemma Room.scan (b : Room io ko js f a ε X) : (header io fo ko js f).cost ≤ X^64 := by
  classical
  have H := fo.length.trans_le b.h
  have Klen (i) := (ko i).length.trans_le ((count_le (K:=K) i).trans b.k)
  have Jlen (i k) := (gis_js io (ko i) (js i) (f i) (a i) ε k).trans (b.family i)
  have aScan : (scanDegree fo ko js f).cost ≤ band X (band X (band X (exponentScan X))) ∧
      (scanDegree fo ko js f).val ≤ X := by
    unfold scanDegree
    refine step H fun i => ?_
    rw [bind_val,bind_cost,tick_cost]
    refine And.imp (Nat.add_le_add (Nat.mul_le_mul_left 3 H)) id ?_
    refine step (Klen i) fun k => ?_
    rw [bind_val,bind_cost,tick_cost]
    refine And.imp (Nat.add_le_add (show 2*(ko i).items.length ≤ 3*X by have := Klen i; omega)) id ?_
    refine step (Jlen i k) fun j => ?_
    rw [bind_val,bind_cost,tick_cost]
    have raw := (gis_mono io (ko i) (js i) (f i) (a i) ε k j).trans (b.family i)
    have len : (f i k j).powers.length ≤ X := by omega
    exact And.imp (Nat.add_le_add (by have := Jlen i k; omega)) id
      (mono (f i k j) len ((degree_le f i k j).trans b.d))
  let u := cmaxM (fun i => do tick fo.items.length; FamilySetup.countCells (ko i).items) fo.items
  have cnt : u.cost ≤ band X (X*(1+FamilySetup.work X)) ∧ u.val ≤ X := by
    refine step H fun i => ?_
    rw [bind_val,bind_cost,tick_cost,FamilySetup.countCells_val]
    exact ⟨Nat.add_le_add (by omega) (FamilySetup.countCells_cost _ (Klen i)),Klen i⟩
  have cap (x : ℕ) (hx : x ≤ X) : opCost 1 x ≤ opB X := by
    have one : 1 ≤ 2^X := Nat.one_le_two_pow
    simpa only [Nat.cast_one] using opCost_nat one (hx.trans (le_two_pow_self _))
  have big := b.big
  simp only [header,bind_cost,nmaxc_cost,pure_cost,Nat.cast_one]
  exact (Nat.add_le_add (FamilySetup.countCells_cost _ (io.length.trans_le b.v))
    (Nat.add_le_add cnt.1 (Nat.add_le_add (cap _ cnt.2)
      (Nat.add_le_add aScan.1 (Nat.add_le_add (cap _ aScan.2) le_rfl))))).trans (scan_poly (by omega))

omit [∀ i k, DecidableEq (J i k)] [∀ i, DecidableEq (K i)] [DecidableEq I] [DecidableEq F] in
lemma Room.mesh (b : Room io ko js f a ε X) (he : 0 < ε)
    (ha : radius (precision f ε) ≤ X) (hm : mS (radius (precision f ε)) ^ degree f ≤ X) :
    (shared io fo ko js f he).cost ≤ X^130 ∧ opCost ε 2 ≤ X^64 := by
  let v := Fintype.card I
  let k := count K
  let d := degree f
  let A := radius (precision f ε)
  have big : 2 ≤ X := (by have := b.big; omega)
  obtain ⟨q₁,q₂,_,_⟩ := gauss_poly X X A d (mS A^d) v k (scalarBits ε) k big le_rfl
    ha b.d hm b.v b.k b.eps b.k
  have tol := ctol_cost v k d ε
  have rad := cradius_cost (fits_tol v k d ε)
  have wt := (cweights_cost A (radius_pos (tolerance_pos v k d he))).trans q₂
  have first := (Nat.add_le_add tol rad).trans q₁
  constructor
  · rw [shared,feed_cost,cgrid_cost,ctol_val,cradius_val,← Nat.add_assoc (ctol v k d ε).cost,
      ← Nat.add_assoc]
    have scan := Room.scan fo b
    have grow : X^64 ≤ X^128 := Nat.pow_le_pow_right (by omega) (by decide)
    have twice : X^64 + X^64 + X^128 ≤ X^130 := by
      rw [pow_add X 128 2]
      have four : 4 ≤ X^2 := Nat.pow_le_pow_left big 2
      exact (show X^64 + X^64 + X^128 ≤ X^128 * 4 by omega).trans (Nat.mul_le_mul_left _ four)
    exact (Nat.add_le_add (Nat.add_le_add scan first) wt).trans twice
  · have h := half_cost_tol v k d ε
    exact h.trans (le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)) ((Nat.le_add_right _ _).trans q₁))

end
end ThresholdCounting.Normal.Family
