module

public import SignedProductGridLargeCore

@[expose] public section
namespace SphericalCovering.SignedProductGridLarge
open SignedProductMoments SignedProductGrid SignedGate AngularLoss Set

/-! # Whole-cell enclosures on the large product grid

A block may cover several consecutive cells at once. A single interval
calculation then covers their entire union, including both endpoints. Every
price row whose range might intersect it must pass, even at a seam. -/

variable {i : Large} {p lo hi : ℕ} {K m : ℝ}
local notation "f₀" => field p K m
local notation "z₀" => z p K m
local notation "S₀" => S p K m
local notation "D₀" => SignedProductMoments.diff (1/(p:ℝ)) S₀ f₀

def start (u : ℕ) : ℕ :=
  let a := 400-u
  let b := 399*(u-1)
  40000*a*(a+b)/(b*b)

def endPoint (k : ℕ) := 40000*(k+1)

def relevant (i : Large) (lo hi : ℕ) :=
  decide (start i.stop ≤ hi ∧ lo*(i.first-1)^2 ≤ endPoint i.first)

def window (lo hi : ℕ) := (FixedBox.ratio lo 40000).join (.ratio hi 40000)
def rho := (FixedBox.nat 0).join (.ratio 1 399)

def test (lo hi : ℕ) : Bool :=
  let Z := window lo hi
  let a := variance Z
  let b := joint Z 3 0
  let c := joint Z 4 0
  let d := correction rho (second Z) (joint Z)
  a.ok && b.ok && c.ok && d.ok && decide (0 ≤ b.lo ∧ c.hi ≤ 6500*FixedBox.S) &&
    Large.rows.all (fun i => !relevant i lo hi ||
      decide (a.hi*1000 ≤ price i.first*FixedBox.S ∧ d.hi+rebate i.first*a.hi ≤ 0))

def check (hi : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (lo = hi) && test hi hi
  | lo, j::js => test lo (lo+j) && check hi (lo+j) js

def Result (p : ℕ) (K m : ℝ) (i : Large) : Prop :=
  field p K m 2 0 ≤ m₂ i ∧ 0 ≤ field p K m 3 0 ∧ field p K m 4 0 ≤ 6500 ∧
    SignedProductMoments.diff (1/(p:ℝ)) (S p K m) (field p K m) ≤
      -(rebate i.first:ℝ)*field p K m 2 0

private theorem metadata (hi : i ∈ Large.rows) :
    6 ≤ i.k.val ∧ i.k.val < i.u.val ∧ i.u.val ≤ 400 ∧ (i.first = 100 → i.u.val = 400) ∧
      let y := 1/(i.u.val-1)-1/399
      (start i.stop:ℝ) ≤ 40000*(y+y^2) := by
  change 6 ≤ (i.first:ℝ) ∧ (i.first:ℝ) < i.stop ∧ (i.stop:ℝ) ≤ 400 ∧
    (i.first = 100 → (i.stop:ℝ) = 400) ∧
      let y := 1/((i.stop:ℝ)-1)-1/399
      (start i.stop:ℝ) ≤ 40000*(y+y^2)
  simp only [Large.rows,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;> norm_num [start]

structure Row (p : ℕ) (K m : ℝ) (i : Large) : Prop where
  law : Law p K m
  dim : 399 ≤ p
  row : i ∈ Large.rows
  lower : i.k.val ≤ K
  upper : K ≤ i.u.val ∨ i.first = 100

namespace Row
variable (g : Row p K m i)
include g

private lemma inverse : 1/w p K = 1/(K-1)-1/p := by
  have hp := g.law.hp
  have hk := g.law.kp
  rw [w,one_div_div,regularD]
  push_cast
  rw [add_sub_cancel_right]
  field_simp
  ring

private lemma z_eq : z₀ = 1/w p K + S₀*(1/w p K)^2 := by
  have := g.law.w_pos
  unfold z
  field_simp

lemma region : (start i.stop:ℝ) ≤ 40000*z₀ ∧
    40000*z₀*(i.k.val-1)^2 ≤ 40000*(i.k.val+1) ∧ 40000*z₀ ≤ 11200 := by
  obtain ⟨hk,hku,hu,hf,he⟩ := metadata g.row
  have hp : (399:ℝ) ≤ p := by exact_mod_cast g.dim
  have hw := one_div_pos.mpr g.law.w_pos
  have hk' : 0 < i.k.val-1 := by linarith
  have h₁ : 1/w p K ≤ 1/(i.k.val-1) := by
    rw [g.inverse]
    exact (sub_le_self _ (by positivity)).trans
      (one_div_le_one_div_of_le hk' (sub_le_sub_right g.lower _))
  have h₂ : 0 ≤ 1/(i.u.val-1)-1/399 := sub_nonneg.mpr
    (one_div_le_one_div_of_le (by linarith) (by linarith))
  have h₃ : 1/(i.u.val-1)-1/399 ≤ 1/w p K := by
    rcases g.upper with h|h
    · rw [g.inverse]
      exact sub_le_sub (one_div_le_one_div_of_le g.law.kp (sub_le_sub_right h _))
        (one_div_le_one_div_of_le (by norm_num) hp)
    rw [hf h];norm_num;exact g.law.w_pos.le
  have hlo : 1/(i.u.val-1)-1/399+(1/(i.u.val-1)-1/399)^2 ≤ z₀ := by
    rw [g.z_eq]
    refine add_le_add h₃ ((pow_le_pow_left₀ h₂ h₃ 2).trans ?_)
    exact le_mul_of_one_le_left (sq_nonneg _) g.law.S_bounds.1
  have hhi : z₀ ≤ 1/(i.k.val-1)+2*(1/(i.k.val-1))^2 := by
    rw [g.z_eq]
    exact add_le_add h₁ (mul_le_mul g.law.S_bounds.2 (pow_le_pow_left₀ hw.le h₁ 2)
      (sq_nonneg _) (by norm_num))
  refine ⟨he.trans (mul_le_mul_of_nonneg_left hlo (by norm_num)),?_,?_⟩
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi
      (by norm_num : (0:ℝ) ≤ 40000)) (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  have ht : 1/(i.k.val-1) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [hhi,ht,pow_le_pow_left₀ (by positivity) ht 2]

lemma relevant_of (hz : 40000*z₀ ∈ Icc (lo:ℝ) hi) : relevant i lo hi := by
  have hk : (1:ℝ) ≤ i.first := le_trans (by norm_num : (1:ℝ) ≤ 6) (metadata g.row).1
  have h₁ := g.region.1.trans hz.2
  have h₂ := (mul_le_mul_of_nonneg_right hz.1 (sq_nonneg _)).trans g.region.2.1
  have hk' : 1 ≤ i.first := by exact_mod_cast hk
  apply decide_eq_true
  constructor
  · exact_mod_cast h₁
  · unfold endPoint
    change (lo:ℝ)*((i.first:ℝ)-1)^2 ≤ 40000*((i.first:ℝ)+1) at h₂
    exact_mod_cast h₂

end Row

private lemma correction_bound {Z : FixedBox} (g : Law p K m) (hp : 399 ≤ p)
    (hz : Z.Contains z₀) : (correction rho (second Z) (joint Z)).Contains D₀ := by
  have hs : rho.Contains (1/(p:ℝ)) := by
    apply (FixedBox.nat_at _).join (FixedBox.ratio_at _ _)
    norm_num only [Nat.cast_zero,Int.cast_one,Int.cast_ofNat]
    exact mem_uIcc.mpr (.inl ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)⟩)
  have hu := second_mem g hz
  have hf := joint_mem g hz
  have ha {X : FixedBox} {x : ℝ} (h : X.Contains x) : (SignedProductGrid.pow X 3).Contains (x^3) := by
    have h₁ : (FixedBox.nat 1).Contains 1 := by simpa using FixedBox.nat_at 1
    rw [show x^3 = 1*x*x*x by ring]
    exact ((h₁.mul h).mul h).mul h
  have hn : ((FixedBox.nat 0).sub (.nat 2)).Contains (-2) := by
    simpa using (FixedBox.nat_at 0).sub (FixedBox.nat_at 2)
  have h₁ : (FixedBox.nat 1).Contains 1 := by simpa using FixedBox.nat_at 1
  have h₂ : (FixedBox.nat 2).Contains 2 := by simpa using FixedBox.nat_at 2
  have h₃ : (FixedBox.nat 3).Contains 3 := by simpa using FixedBox.nat_at 3
  have h₄ : (FixedBox.nat 4).Contains 4 := by simpa using FixedBox.nat_at 4
  have h₆ : (FixedBox.nat 6).Contains 6 := by simpa using FixedBox.nat_at 6
  have h₁₀ : (FixedBox.nat 10).Contains 10 := by simpa using FixedBox.nat_at 10
  have h₁₅ : (FixedBox.nat 15).Contains 15 := by simpa using FixedBox.nat_at 15
  have hv := hu.sub h₁
  have hA₄ := (hs.mul (hf 0 4)).add ((h₃.mul (h₁.sub hs)).mul hv.sq)
  have hA₅ := (hs.sq.mul (hf 0 5)).add ((((h₁₀.mul hs).mul (h₁.sub hs)).mul hv).mul (hf 0 3))
  have hA₆ := (((ha hs).mul (hf 0 6)).add ((hs.sq.mul (h₁.sub hs)).mul
    (((h₁₅.mul hv).mul (hf 0 4)).add (h₁₀.mul (hf 0 3).sq)))).add
    ((((h₁₅.mul hs).mul (h₁.sub hs)).mul (h₁.sub (h₂.mul hs))).mul (ha hv))
  have hC₃ := (hs.mul (hf 1 3)).add (((h₃.mul (h₁.sub hs)).mul hv).mul (hf 1 1))
  have hC₄ := (hs.sq.mul (hf 1 4)).add ((hs.mul (h₁.sub hs)).mul
    (((h₄.mul (hf 1 1)).mul (hf 0 3)).add ((h₆.mul (hf 1 2)).mul hv)))
  have hD₂ := (hs.mul (hf 2 2)).add ((h₁.sub hs).mul
    (((hf 2 0).mul hv).add (h₂.mul (hf 1 1).sq)))
  exact ((((hn.mul hu).mul (hf 1 2)).add (hu.sq.mul hA₄)).sub
    (h₄.mul (((hf 2 1).sub ((h₂.mul hu).mul hC₃)).add (hu.sq.mul hA₅)))).add
    (h₄.mul ((hD₂.sub ((h₂.mul hu).mul hC₄)).add (hu.sq.mul hA₆)))

lemma test_sound (g : Row p K m i) (hz : 40000*z₀ ∈ Icc (lo:ℝ) hi) (ht : test lo hi) :
    Result p K m i := by
  let Z := window lo hi
  have hZ : Z.Contains z₀ := by
    apply (FixedBox.ratio_at _ _).join (FixedBox.ratio_at _ _)
    push_cast
    exact mem_uIcc.mpr (.inl ⟨(div_le_iff₀ (by norm_num)).mpr (by linarith only [hz.1]),
      (le_div_iff₀ (by norm_num)).mpr (by linarith only [hz.2])⟩)
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := ht
  have h₁ := List.all_eq_true.mp hf i g.row
  rw [g.relevant_of hz] at h₁
  simp only [Bool.not_true,Bool.false_or,decide_eq_true_eq] at h₁
  have hv := (variance_mem g.law hZ ha).2
  have hm := (joint_mem g.law hZ 3 0 hb).1
  have hn := (joint_mem g.law hZ 4 0 hc).2
  have hq := (correction_bound g.law g.dim hZ hd).2
  have he' := of_decide_eq_true he
  have hb₁ : 0 ≤ ((joint Z 3 0).lo:ℝ) := by exact_mod_cast he'.1
  have hc₁ : ((joint Z 4 0).hi:ℝ) ≤ 6500*FixedBox.S := by exact_mod_cast he'.2
  have ha₁ : ((variance Z).hi:ℝ)*1000 ≤ (price i.first:ℝ)*FixedBox.S := by exact_mod_cast h₁.1
  have hd₁ : ((correction rho (second Z) (joint Z)).hi:ℝ)+(rebate i.first:ℝ)*(variance Z).hi ≤ 0 := by
    exact_mod_cast h₁.2
  have hs : 0 < (FixedBox.S:ℝ) := by norm_num [FixedBox.S]
  refine ⟨hv.trans ((div_le_div_iff₀ hs (by norm_num : (0:ℝ) < 1000)).mpr ha₁),
    (div_nonneg hb₁ hs.le).trans hm,hn.trans ((div_le_iff₀ hs).mpr hc₁),?_⟩
  have hq' := (le_div_iff₀ hs).mp hq
  have hv' := mul_le_mul_of_nonneg_left ((le_div_iff₀ hs).mp hv) (Nat.cast_nonneg (α := ℝ) (rebate i.first))
  apply le_of_mul_le_mul_right _ hs
  linarith only [hd₁,hq',hv']

theorem check_sound {widths : List ℕ} (g : Row p K m i) (hz : 40000*z₀ ∈ Icc (lo:ℝ) hi)
    (ht : check hi lo widths) : Result p K m i := by
  induction widths generalizing lo with
  | nil =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ht
    rw [ht.1] at hz
    exact test_sound g hz ht.2
  | cons a tail ih =>
    rw [check,Bool.and_eq_true] at ht
    rcases le_total (40000*z₀) (↑(lo+a:ℕ):ℝ) with h|h
    · exact test_sound g ⟨hz.1,h⟩ ht.1
    exact ih ⟨h,hz.2⟩ ht.2

end SphericalCovering.SignedProductGridLarge
