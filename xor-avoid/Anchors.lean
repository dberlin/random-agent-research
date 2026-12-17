module
public import Plant
@[expose] public section
namespace MissingWord.Xor
open Finset Filling
open scoped Classical
noncomputable section
variable {m n a M r k h d : ℕ} {η b W s τ L : ℝ}

def grid (m : ℕ) : Finset ℝ := (Icc 3 m).image Nat.cast

theorem in_grid (z : ℕ) (a : 3≤z) (l : z≤m) : (z:ℝ) ∈ grid m :=
  mem_image.mpr ⟨z,mem_Icc.mpr ⟨a,l⟩,rfl⟩

theorem space (bound : 3+2*h*(d+1)^2 ≤ m) (x : ℝ) (p : x ∈ grid m) :
    ∃ y : ℝ,(h:ℝ) ≤ |y| ∧ ∀ j : ℕ,j<d+1 → x+y*((j:ℝ)+1)^2 ∈ grid m := by
  obtain ⟨u,hq,rfl⟩ := mem_image.mp p
  obtain ⟨l,r⟩ := mem_Icc.mp hq
  have z (j : ℕ) (b : j<d+1) := Nat.mul_le_mul_left h (Nat.pow_le_pow_left (show j+1 ≤ d+1 by omega) 2)
  by_cases a : u+h*(d+1)^2 ≤ m
  · refine ⟨h,by simp,fun j p => ?_⟩
    have y := in_grid (u+h*(j+1)^2) (by omega) (show u+h*(j+1)^2 ≤ m by have := z j p; omega)
    push_cast at y; exact y
  · refine ⟨-(h:ℝ),by simp,fun j p => ?_⟩
    have s : 3+h*(j+1)^2 ≤ u := by rw [mul_assoc] at bound; have := z j p; omega
    have y := in_grid (u-h*(j+1)^2) (by omega) (show u-h*(j+1)^2 ≤ m by omega)
    rw [Nat.cast_sub (by omega)] at y; push_cast at y
    rwa [neg_mul,← sub_eq_add_neg]

structure Anchors (η b : ℝ) (k M r h : ℕ) (τ L : ℝ) : Prop where
  base : 3≤k
  mid : k≤M
  spacing : k+r=2*M
  high : 4≤k*η
  scale : τ*k=η
  low : 1/b+10 ≤ τ*(M-1)
  pos : 0<τ
  size : L=100/b
  width : 0<h
  sep : ((k:ℝ)-2)*(48*L/h*(M-k))+((r:ℝ)-2)*(48*L/h*(r-M)) < τ

theorem choose_anchors (e : 0<η) (b : ℝ) : ∃ k M r h τ L,Anchors η b k M r h τ L := by
  obtain ⟨k,lk⟩ := exists_nat_gt (max (3:ℝ) (4/η))
  have a : (3:ℝ) ≤ k := (le_max_left ..).trans lk.le
  have q : (0:ℝ)<k := by linarith
  let τ := η/k
  have u : 0<τ := by unfold τ; positivity
  obtain ⟨M,lM⟩ := exists_nat_gt (max (k:ℝ) ((1/b+10)/τ+1))
  have z : (k:ℝ) ≤ M := (le_max_left ..).trans lM.le
  have zm : k≤M := by exact_mod_cast z
  let r := 2*M-k
  let L := 100/b
  let D := ((k:ℝ)-2)*(48*L*(M-k))+((r:ℝ)-2)*(48*L*(r-M))
  obtain ⟨h,hh⟩ := exists_nat_gt (max (0:ℝ) (D/τ))
  have hp : (0:ℝ)<h := (le_max_left ..).trans_lt hh
  refine ⟨k,M,r,h,τ,L,by exact_mod_cast a,zm,by unfold r; omega,
    (div_le_iff₀ e).mp ((le_max_right ..).trans lk.le),div_mul_cancel₀ η q.ne',?_,u,rfl,by exact_mod_cast hp,?_⟩
  · have v := (le_max_right (k:ℝ) ((1/b+10)/τ+1)).trans lM.le
    rw [mul_comm,← div_le_iff₀ u]; linarith
  · have v := (div_lt_iff₀ u).mp ((le_max_right ..).trans_lt hh)
    have v' : D/h < τ := (div_lt_iff₀ hp).mpr (by linarith)
    exact lt_of_eq_of_lt (by unfold D; ring) v'

structure Envelope (f : ℝ → ℝ) (m M r : ℕ) (η b : ℝ) : Prop where
  pos : ∀ j : ℕ, j≤m → 0≤f j
  gap : 10*η ≤ f 0-f 1
  top : f 0 ≤ 2
  upper : ∀ j : ℕ, 2≤j → j≤m → f j ≤ (j:ℝ)^3/b
  special : ∀ j : ℕ, j=M ∨ j=r → f j ≤ M/b

theorem calibrate (P : Answers n a s W) (C : Counts m) (q : Parameters C η b M r)
    (e : 0<η) (p : 0<b) (hs : s=1/2+100*η) (l : s≤1) (lm : 2 ≤ M) (mid : M≤r) (hi : r≤m)
    (hm : (m:ℝ) ≤ η*n) (hn : 4≤η^3*n) (sz : Fintype.card (Word a) = 2*n) :
    Envelope (H P C η) m M r η b := by
  have es : η ≤ 1/16 := by linarith
  have u : (m:ℝ) ≤ n := hm.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have a' := C.retain e sz hn q.upper (q.moment.trans (by gcongr))
  obtain ⟨z,y⟩ := planted P C hm l (by linarith) a'
  have g (j : ℕ) (hj : j≤m) : 0 ≤ H P C η j := positive P C hm ⟨j,by omega⟩
  have f₀ : 0 ≤ H P C η 0 := by simpa using g 0 (by omega)
  have f₁ : 0 ≤ H P C η 1 := by simpa using g 1 (by omega)
  have v := y 0; simp only [ite_true,Fin.val_zero,Nat.cast_zero] at v
  let one : Slot m := ⟨1,by omega⟩
  have w := y one
  have ne : one≠0 := fun a => by have := congrArg Fin.val a; simp [one] at this
  rw [q.one one rfl,ite_eq_right ne,show one.val=1 from rfl,Nat.cast_one] at w
  have h₀ : H P C η 0 ≤ 2 := by linarith [mul_le_mul_of_nonneg_right q.zero.1 f₀]
  have h₁ : H P C η 1 ≤ 2 := by nlinarith
  have u (i : Slot m) : C.p i * H P C η i.val ≤ 1 := (y i).trans (by split <;> linarith)
  refine ⟨g,?_,h₀,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right q.zero.2 f₀,mul_le_mul_of_nonneg_right h₀ e.le,
      mul_le_mul_of_nonneg_right h₁ e.le,mul_le_mul_of_nonneg_right l e.le]
  · intro j hj jm
    let i : Slot m := ⟨j,by omega⟩
    rw [le_div_iff₀ p,mul_comm]
    exact (mul_le_mul_of_nonneg_right (q.cubic i hj) (g j jm)).trans
      (by rw [mul_right_comm]; exact mul_le_of_le_one_left (by positivity) (u i))
  · intro j hj
    let i : Slot m := ⟨j,by omega⟩
    rw [le_div_iff₀ p,mul_comm]
    exact (mul_le_mul_of_nonneg_right (q.anchor i hj) (g j (by omega))).trans
      (by rw [mul_right_comm]; exact mul_le_of_le_one_left (by positivity) (u i))

theorem bands {f : ℝ → ℝ} (F : Envelope f m M r η b) (A : Anchors η b k M r h τ L)
    (e : 0<η) (es : η≤1) (p : 0<b) (bs : b≤1) (hi : r≤m) :
    Bands (grid m) f η L τ k M r := by
  have k₁ := A.base; have k₂ := A.mid; have k₃ := A.spacing
  have l : 1 ≤ 1/b := (le_div_iff₀ p).mpr (by linarith)
  have eL : L = 100*(1/b) := by rw [A.size]; ring
  have lp : 100 ≤ L := by linarith
  have f₀ : 0≤f 0 := by simpa using F.pos 0 (by omega)
  have f₁ : 0≤f 1 := by simpa using F.pos 1 (by omega)
  have top := F.top; have gap := F.gap
  have c (j : ℕ) (a : 2≤j) (b : j≤m) : |residual f j|+2*j*η ≤ f j+6*j := by
    have u : (2:ℝ) ≤ j := by exact_mod_cast a
    unfold residual; rw [← le_sub_iff_add_le,abs_le]
    constructor <;> nlinarith [F.pos j b]
  refine ⟨by linarith,?_,in_grid k k₁ (by omega),in_grid M (by omega) (by omega),
    in_grid r (by omega) hi,by exact_mod_cast k₂,by exact_mod_cast k₃,?_,?_,?_,?_⟩
  · intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact_mod_cast (mem_Icc.mp hj).1
  · have z := c 2 le_rfl (by omega); have y := F.upper 2 le_rfl (by omega)
    norm_num at z y
    rw [div_eq_mul_inv] at y
    rw [one_div] at eL l
    linarith
  · intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨m₀,m₁⟩ := mem_Icc.mp hj
    apply (c j (by omega) m₁).trans
    have z : (3:ℝ) ≤ j := by exact_mod_cast m₀
    have u : f j ≤ (j:ℝ)^3*(1/b) := by rw [← mul_div_assoc,mul_one]; exact F.upper _ (by omega) m₁
    have y : (j:ℝ)^3+6*j ≤ 100*j*((j:ℝ)-1)^2 := by
      have a := mul_le_mul_of_nonneg_right (show (j:ℝ)^2+6 ≤ 100*((j:ℝ)-1)^2 by nlinarith) (Nat.cast_nonneg j)
      linarith
    rw [eL]; linarith [mul_le_mul_of_nonneg_right y (show 0≤1/b by positivity),
      mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) j)]
  · have z : (3:ℝ) ≤ k := by exact_mod_cast k₁
    unfold residual
    linarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg k),F.pos k (by omega),A.high,
      congrArg (fun v => v*((k:ℝ)-1)) A.scale,show 0 ≤ (k:ℝ)*η by positivity]
  · have t (j : ℕ) (a : j=M ∨ j=r) : |residual f j| + 2*j*η ≤ (j:ℝ)*(j-1)*τ := by
      apply (c j (by omega) (by omega)).trans
      have g : (M:ℝ) ≤ j := by exact_mod_cast (show M≤j by omega)
      have y : (1/b+10) ≤ τ*(j-1) := A.low.trans (mul_le_mul_of_nonneg_left (by linarith) A.pos.le)
      have q : f j ≤ (j:ℝ)*(1/b) := (F.special j a).trans (by rw [← mul_div_assoc,mul_one]; gcongr)
      linarith [mul_le_mul_of_nonneg_left y (Nat.cast_nonneg j),Nat.cast_nonneg (α := ℝ) j]
    rintro _ (rfl|rfl)
    · exact t _ (.inl rfl)
    · exact t _ (.inr rfl)

theorem obstruction (A : Anchors η b k M r h τ L) (e : 0<η) (es : η≤1/16)
    (p : 0<b) (small : 4*b ≤ η^3) (hi : r≤m) (hm : (m:ℝ) ≤ η*n)
    (hn : 4≤η^3*n) (sz : Fintype.card (Word a) = 2*n) (hs : s=1/2+100*η) (l : s≤1)
    (P : Answers n a s W) (room : 3+2*h*(d+1)^2 ≤ m) :
    η < (2:ℝ)*n*(W*(1-η)^d) := by
  have k₁ := A.base; have k₂ := A.mid; have k₃ := A.spacing
  obtain ⟨C,hC⟩ := make_counts e es p small (by omega : 3≤M) (by omega) (by omega) hi
  have F := calibrate P C hC e p hs l (by omega) (by omega) hi hm hn sz
  have l' : η ≤ 1 := by linarith
  have B := bands F A e l' p (by linarith [pow_le_pow_left₀ e.le l' 3]) hi
  obtain ⟨f,t,cost,deg,tail,id⟩ := spectrum P C e l' hm
  by_contra! bad
  apply not_le.mpr A.sep
  apply grid_gap B (square_smooth B.nonneg (by exact_mod_cast A.width) (space room))
    _ (truncate_degree d (fun i => degree n (tests i)) f t deg)
  intro x hx
  rw [id]
  apply (truncate_error d (fun i => degree n (tests i)) f t (pow_nonneg (sub_nonneg.mpr l') d) cost _).trans
  · rw [sz,Nat.cast_mul,Nat.cast_ofNat]; exact bad
  intro z i high
  have u : ∃ j : Slot m, x = (j.val:ℝ) := by
    rcases hx with h|h|h|h
    · exact ⟨⟨0,by omega⟩,by simp [h]⟩
    · exact ⟨⟨1,by omega⟩,by simp [h]⟩
    · exact ⟨⟨2,by omega⟩,by simp [h]⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact ⟨⟨j,Nat.lt_succ_of_le (mem_Icc.mp hj).2⟩,rfl⟩
  obtain ⟨j,rfl⟩ := u
  exact (tail z i j).trans (pow_le_pow_of_le_one (by linarith) (by linarith) high.le)

#print axioms obstruction
#print axioms space
#print axioms choose_anchors
#print axioms calibrate
#print axioms bands
end
end MissingWord.Xor
