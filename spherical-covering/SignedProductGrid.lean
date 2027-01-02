module

public import SignedProductMoments
public import FixedBoxSum

@[expose] public section
namespace SphericalCovering.SignedProductGrid
open SignedProductMoments Set Finset

/-! # Product-law moment cells

Each mesh cell encloses the whole interval of continued-fraction parameters.
The same moment recursion feeds the variance correction and the two higher
empirical moments. All numerical projections use integer arithmetic. -/

local instance (j : ℕ) : OfNat FixedBox j := ⟨FixedBox.nat j⟩
local instance : Add FixedBox := ⟨FixedBox.add⟩
local instance : Sub FixedBox := ⟨FixedBox.sub⟩
local instance : Mul FixedBox := ⟨FixedBox.mul⟩
local instance : Div FixedBox := ⟨FixedBox.div⟩
local instance : Neg FixedBox := ⟨fun x => FixedBox.sub 0 x⟩

variable {p : ℕ} {K m : ℝ} {Z : FixedBox}
local notation "S₀" => S p K m
local notation "f₀" => field p K m
local notation "z₀" => z p K m
local notation "R₀" => R p K m
local notation "M₀" => M p K m
local notation "s₀" => 1/(p:ℝ)

private lemma zero : (0:FixedBox).Contains 0 := by simpa using! FixedBox.nat_at 0
private lemma one : (1:FixedBox).Contains 1 := by simpa using! FixedBox.nat_at 1
private lemma neg {A : FixedBox} {x : ℝ} (ha : A.Contains x) : (-A).Contains (-x) := by
  rw [← zero_sub];exact zero.sub ha

def pow (x : FixedBox) : ℕ → FixedBox
  | 0 => 1
  | n+1 => pow x n*x

private lemma pow_mem {A : FixedBox} {x : ℝ} (ha : A.Contains x) (n : ℕ) :
    (pow A n).Contains (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one
  | succ n ih => rw [pow_succ];exact ih.mul ha

open FixedBox (sum)

def mesh (g i : ℕ) := (FixedBox.ratio i g).join (FixedBox.ratio (i+1) g)

private lemma mesh_mem {g i : ℕ} {x : ℝ} (hx : x ∈ Icc ((i:ℝ)/g) (((i:ℝ)+1)/g)) :
    (mesh g i).Contains x := by
  apply (FixedBox.ratio_at _ _).join (FixedBox.ratio_at _ _)
  push_cast
  exact mem_uIcc.mpr (.inl hx)

def initial (j : ℕ) := FixedBox.join 0 (.nat j)
def backward (Z : FixedBox) : ℕ → FixedBox
  | 0 => initial 33
  | k+1 => FixedBox.nat (32-k)/(1+Z*backward Z k)

def ratio (Z : FixedBox) (j : ℕ) :=
  if j ≤ 33 then backward Z (33-j) else initial j

def raw (Z : FixedBox) : ℕ → FixedBox
  | 0 => 1
  | 1 => 1
  | k+2 => raw Z (k+1)*(ratio Z (k+2)/ratio Z 1)

def second (Z : FixedBox) := ratio Z 2 / ratio Z 1

def signed (j : ℕ) := pow (-1) j

def central (Z : FixedBox) (j : ℕ) : FixedBox :=
  match j with
  | 0 => 1
  | 1 => 0
  | 2 => second Z-1
  | k+3 => sum (k+4) fun a => signed (k+3-a)*FixedBox.nat ((k+3).choose a)*raw Z a

def joint (Z : FixedBox) : ℕ → ℕ → FixedBox
  | 0, h => central Z h
  | j+1, h => if j = 0 ∧ h = 0 then 0 else
    let v := second Z-1
    joint Z j (h+2) - 2*v*joint Z j (h+1) - v*joint Z j h

def variance (Z : FixedBox) :=
  let u := second Z
  u.sq*(u*(4+ratio Z 3/ratio Z 2*(ratio Z 4/ratio Z 2-4))-1)

section Law
variable (g : Law p K m) (hz : Z.Contains (z p K m))
include g hz

omit hz in
private lemma initial_mem {j : ℕ} (hj : 0 < j) : (initial j).Contains (R₀ j) :=
  zero.join (FixedBox.nat_at _) (mem_uIcc.mpr (.inl ⟨(g.R_pos hj).le,g.R_le hj⟩))

private lemma backward_mem (k : ℕ) (hk : k < 33) :
    (backward Z k).Contains (R₀ (33-k)) := by
  induction k with
  | zero => exact initial_mem g (by decide : 0 < 33)
  | succ k ih =>
    rw [g.R_step (by omega : 0 < 33-(k+1)),show 33-(k+1)+1 = 33-k by omega,
      show 33-(k+1) = 32-k by omega]
    exact (FixedBox.nat_at _).div (one.add (hz.mul (ih (by omega))))

lemma ratio_mem {j : ℕ} (hj : 0 < j) : (ratio Z j).Contains (R₀ j) := by
  unfold ratio
  split
  · simpa only [show 33-(33-j) = j by omega] using backward_mem g hz (33-j) (by omega)
  exact initial_mem g hj

lemma second_mem : (second Z).Contains S₀ := by
  rw [g.S_eq]
  exact (ratio_mem g hz (by decide)).div (ratio_mem g hz (by decide))

lemma raw_mem (j : ℕ) : (raw Z j).Contains (M₀ j) := by
  induction j with
  | zero => rw [g.M_zero];exact one
  | succ j ih =>
    cases j with
    | zero => rw [g.M_one];exact one
    | succ j =>
      rw [g.M_step (by omega : 0 < j+1+1)]
      exact ih.mul ((ratio_mem g hz (by omega : 0 < j+2)).div (ratio_mem g hz (by decide : 0 < 1)))

lemma central_mem (j : ℕ) : (central Z j).Contains (f₀ 0 j) := by
  match j with
  | 0 => rw [g.field_zero];exact one
  | 1 => rw [g.field_one];exact zero
  | 2 => rw [g.field_two];exact (second_mem g hz).sub one
  | k+3 =>
    rw [g.U_eq,central]
    apply FixedBox.sum_mem
    intro a _
    exact ((pow_mem (neg one) _).mul (FixedBox.nat_at _)).mul (raw_mem g hz a)

omit g hz in
private lemma two : (2:FixedBox).Contains 2 := by simpa using! FixedBox.nat_at 2

lemma joint_mem (j h : ℕ) : (joint Z j h).Contains (f₀ j h) := by
  induction j generalizing h with
  | zero => exact central_mem g hz h
  | succ j ih =>
    rw [joint]
    split
    · next he => obtain ⟨rfl,rfl⟩ := he;rw [g.Y_center];exact zero
    rw [g.field_step]
    have hv := (second_mem g hz).sub one
    exact ((ih _).sub ((two.mul hv).mul (ih _))).sub (hv.mul (ih _))

lemma variance_mem : (variance Z).Contains (f₀ 2 0) := by
  rw [g.variance]
  have h₂ := ratio_mem g hz (by decide : 0 < 2)
  have h₄ : (4:FixedBox).Contains 4 := by simpa using! FixedBox.nat_at 4
  have hu := second_mem g hz
  exact hu.sq.mul ((hu.mul (h₄.add (((ratio_mem g hz (by decide)).div h₂).mul
    (((ratio_mem g hz (by decide)).div h₂).sub h₄)))).sub one)

end Law

def correction (s u : FixedBox) (f : ℕ → ℕ → FixedBox) :=
  let v := u-1
  let A₄ := s*f 0 4+3*(1-s)*v.sq
  let A₅ := s.sq*f 0 5+10*s*(1-s)*v*f 0 3
  let A₆ := pow s 3*f 0 6+s.sq*(1-s)*(15*v*f 0 4+10*(f 0 3).sq)+15*s*(1-s)*(1-2*s)*pow v 3
  let C₃ := s*f 1 3+3*(1-s)*v*f 1 1
  let C₄ := s.sq*f 1 4+s*(1-s)*(4*f 1 1*f 0 3+6*f 1 2*v)
  let D₂ := s*f 2 2+(1-s)*(f 2 0*v+2*(f 1 1).sq)
  (-2)*u*f 1 2+u.sq*A₄-4*(f 2 1-2*u*C₃+u.sq*A₅)+4*(D₂-2*u*C₄+u.sq*A₆)

private lemma correction_mem {s u : FixedBox} {a b : ℝ}
    {f : ℕ → ℕ → FixedBox} {F : ℕ → ℕ → ℝ} (hs : s.Contains a) (hu : u.Contains b)
    (hf : ∀ j h, (f j h).Contains (F j h)) : (correction s u f).Contains (diff a b F) := by
  have h₂ : (2:FixedBox).Contains 2 := by simpa using! FixedBox.nat_at 2
  have h₃ : (3:FixedBox).Contains 3 := by simpa using! FixedBox.nat_at 3
  have h₄ : (4:FixedBox).Contains 4 := by simpa using! FixedBox.nat_at 4
  have h₆ : (6:FixedBox).Contains 6 := by simpa using! FixedBox.nat_at 6
  have h₁₀ : (10:FixedBox).Contains 10 := by simpa using! FixedBox.nat_at 10
  have h₁₅ : (15:FixedBox).Contains 15 := by simpa using! FixedBox.nat_at 15
  have hv := hu.sub one
  have hA₄ := (hs.mul (hf 0 4)).add ((h₃.mul (one.sub hs)).mul hv.sq)
  have hA₅ := (hs.sq.mul (hf 0 5)).add ((((h₁₀.mul hs).mul (one.sub hs)).mul hv).mul (hf 0 3))
  have hA₆ := (((pow_mem hs 3).mul (hf 0 6)).add ((hs.sq.mul (one.sub hs)).mul
    (((h₁₅.mul hv).mul (hf 0 4)).add (h₁₀.mul (hf 0 3).sq)))).add
    ((((h₁₅.mul hs).mul (one.sub hs)).mul (one.sub (h₂.mul hs))).mul (pow_mem hv 3))
  have hC₃ := (hs.mul (hf 1 3)).add (((h₃.mul (one.sub hs)).mul hv).mul (hf 1 1))
  have hC₄ := (hs.sq.mul (hf 1 4)).add ((hs.mul (one.sub hs)).mul
    (((h₄.mul (hf 1 1)).mul (hf 0 3)).add ((h₆.mul (hf 1 2)).mul hv)))
  have hD₂ := (hs.mul (hf 2 2)).add ((one.sub hs).mul
    (((hf 2 0).mul hv).add (h₂.mul (hf 1 1).sq)))
  exact (((((neg h₂).mul hu).mul (hf 1 2)).add (hu.sq.mul hA₄)).sub
    (h₄.mul (((hf 2 1).sub ((h₂.mul hu).mul hC₃)).add (hu.sq.mul hA₅)))).add
    (h₄.mul ((hD₂.sub ((h₂.mul hu).mul hC₄)).add (hu.sq.mul hA₆)))

@[ext] structure Product where
  s : FixedBox
  m : FixedBox
  reb : FixedBox

@[ext] structure Raised where
  cubic : FixedBox
  quartic : FixedBox

structure Product.Mem (x : Product) (p : ℕ) (K m : ℝ) : Prop where
  s : x.s.Contains (S p K m)
  m₂ : x.m.Contains (field p K m 2 0)
  reb : x.reb.Contains (-diff (1/(p:ℝ)) (S p K m) (field p K m))

structure Raised.Mem (x : Raised) (p : ℕ) (K m : ℝ) : Prop where
  cubic : x.cubic.Contains (SignedProductMoments.raised (1/(p:ℝ)) (S p K m) (field p K m) 3)
  quartic : x.quartic.Contains (SignedProductMoments.raised (1/(p:ℝ)) (S p K m) (field p K m) 4)

def inverseDim := FixedBox.join (.ratio 1 398) (.ratio 1 321)

private lemma inverseDim_mem (hp : 321 ≤ p) (hu : p ≤ 398) :
    inverseDim.Contains (1/(p:ℝ)) := by
  apply (FixedBox.ratio_at _ _).join (FixedBox.ratio_at _ _)
  norm_num only [Int.cast_one,Int.cast_ofNat]
  have hp' : (321:ℝ) ≤ p := by exact_mod_cast hp
  exact mem_uIcc.mpr (.inl ⟨one_div_le_one_div_of_le (by linarith) (by exact_mod_cast hu),
    one_div_le_one_div_of_le (by norm_num) hp'⟩)

def productCell (i : ℕ) : Product :=
  let Z := mesh 60000 i
  ⟨second Z,variance Z,-correction inverseDim (second Z) (joint Z)⟩

lemma productCell_mem (g : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398) {i : ℕ}
    (hz : z₀ ∈ Icc ((i:ℝ)/60000) (((i:ℝ)+1)/60000)) : (productCell i).Mem p K m := by
  have he := mesh_mem (g := 60000) (i := i) (x := z₀) (by norm_num;exact hz)
  exact ⟨second_mem g he,variance_mem g he,
    neg (correction_mem (inverseDim_mem hp hu) (second_mem g he) (joint_mem g he))⟩

/-! The bivariate power series has no constant or linear terms. Skip
every convolution product whose total degree is too small for either
factor. This applies before evaluating any costly higher moment. -/

def entry (Z : FixedBox) (j h : ℕ) :=
  if 1 < j+h then joint Z j h / FixedBox.nat (j.factorial*h.factorial) else 0

def convolution (Z : FixedBox) : ℕ → ℕ → ℕ → FixedBox
  | 0,j,h => if j = 0 ∧ h = 0 then 1 else 0
  | 1,j,h => entry Z j h
  | r+2,j,h =>
    sum (j+1) fun a => sum (h+1) fun b =>
      if 2*(r+1) ≤ a+b ∧ 1 < j-a+(h-b) then
        convolution Z (r+1) a b * entry Z (j-a) (h-b)
      else 0

private lemma sparse (f : ℕ → ℕ → ℝ) (r j h : ℕ) (hsmall : j+h < 2*r) :
    powers f r j h = 0 := by
  induction r generalizing j h with
  | zero => omega
  | succ r ih =>
    rw [powers]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    simp only [Finset.mem_range] at ha hb
    by_cases hs : a+b < 2*r
    · rw [ih a b hs,zero_mul]
    rw [fields,ite_eq_right (by omega),mul_zero]

private lemma convolution_mem (g : Law p K m) (hz : Z.Contains z₀) (r j h : ℕ) :
    (convolution Z r j h).Contains (powers f₀ r j h) := by
  have he (a b : ℕ) : (entry Z a b).Contains (fields f₀ a b) := by
    rw [entry,fields]
    split
    · rw [← Nat.cast_mul]
      exact (joint_mem g hz _ _).div (FixedBox.nat_at _)
    exact zero
  induction r generalizing j h with
  | zero => rw [convolution,powers];split <;> first | exact one | exact zero
  | succ r ih =>
    cases r with
    | zero =>
      rw [convolution,powers,Finset.sum_eq_single_of_mem 0 (by simp),
        Finset.sum_eq_single_of_mem 0 (by simp)]
      · simpa only [powers,ite_true,and_self,one_mul,Nat.sub_zero] using he j h
      · intro b _ hb; simp [powers,hb]
      intro a _ ha; simp [powers,ha]
    | succ r =>
      rw [convolution,powers]
      apply FixedBox.sum_mem
      intro a _
      apply FixedBox.sum_mem
      intro b _
      split
      · exact (ih _ _).mul (he _ _)
      · next hx =>
        by_cases hs : 2*(r+1) ≤ a+b
        · rw [fields,ite_eq_right (fun h => hx ⟨hs,h⟩),mul_zero];exact zero
        rw [sparse _ _ _ _ (lt_of_not_ge hs),zero_mul];exact zero

def prefactor (s : FixedBox) : ℕ → FixedBox
  | 0 => 1
  | r+1 => prefactor s r*(1-FixedBox.nat r*s)/FixedBox.nat (r+1)

private lemma prefactor_mem {s : FixedBox} {a : ℝ} (hs : s.Contains a) (r : ℕ) :
    (prefactor s r).Contains (factor a r) := by
  induction r with
  | zero => simpa [factor,prefactor] using one
  | succ r ih =>
    have he : factor a (r+1) = factor a r * (1-r*a) / (↑(r+1:ℕ):ℝ) := by
      rw [factor,factor,prod_range_succ,Nat.factorial_succ,Nat.cast_mul]
      ring
    rw [he]
    exact (ih.mul (one.sub ((FixedBox.nat_at _).mul hs))).div (FixedBox.nat_at _)

def portion (s Z : FixedBox) (j h : ℕ) :=
  FixedBox.nat (j.factorial*h.factorial) * sum ((j+h)/2) fun r =>
    prefactor s (r+1) * convolution Z (r+1) j h * pow s (j+h-2-(r+1))

private lemma shift (n : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.Icc 1 n, f r) = ∑ a ∈ Finset.range n, f (a+1) := by
  symm
  refine Finset.sum_bij' (fun a _ => a+1) (fun r _ => r-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    simp only [Finset.mem_Icc,Finset.mem_range] <;> intros <;> omega

private lemma portion_mem (g : Law p K m) (hz : Z.Contains z₀) {s : FixedBox} {a : ℝ}
    (hs : s.Contains a) (j h : ℕ) : (portion s Z j h).Contains (part a f₀ j h) := by
  rw [portion,part,← Nat.cast_mul,shift]
  refine (FixedBox.nat_at _).mul (FixedBox.sum_mem ?_)
  exact fun _ _ => ((prefactor_mem hs _).mul (convolution_mem g hz _ _ _)).mul (pow_mem hs _)

def empirical (s Z : FixedBox) (l : ℕ) :=
  sum (l+1) fun j => FixedBox.nat (l.choose j)*pow (-(second Z)) (l-j)*
    (portion s Z j (2*(l-j))-4*portion s Z j (2*(l-j)+1)+4*portion s Z j (2*(l-j)+2))

lemma empirical_mem (g : Law p K m) (hz : Z.Contains z₀) {s : FixedBox} {a : ℝ}
    (hs : s.Contains a) (l : ℕ) :
    (empirical s Z l).Contains (SignedProductMoments.raised a S₀ f₀ l) := by
  have h₄ : (4:FixedBox).Contains 4 := by simpa using! FixedBox.nat_at 4
  rw [empirical,SignedProductMoments.raised]
  apply FixedBox.sum_mem
  intro j _
  have he := portion_mem g hz hs j
  exact ((FixedBox.nat_at _).mul (pow_mem (neg (second_mem g hz)) _)).mul
    (((he _).sub (h₄.mul (he _))).add (h₄.mul (he _)))

def raisedCell (i : ℕ) : Raised :=
  let Z := mesh 3333 i
  ⟨empirical inverseDim Z 3,empirical inverseDim Z 4⟩

lemma raisedCell_mem (g : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398) {i : ℕ}
    (hz : z₀ ∈ Icc ((i:ℝ)/3333) (((i:ℝ)+1)/3333)) : (raisedCell i).Mem p K m := by
  have he := mesh_mem (g := 3333) (i := i) (x := z₀) (by norm_num;exact hz)
  have hs := inverseDim_mem hp hu
  exact ⟨empirical_mem g he hs 3,empirical_mem g he hs 4⟩

/-! Checked blocks cache both ends of each interval. A table entry is
accepted only if all three (respectively two) projections agree exactly,
including the validity bits. Outside the cached range evaluate directly. -/

def rowP (a b c d e f : ℤ) : Product := ⟨⟨a,b,true⟩,⟨c,d,true⟩,⟨e,f,true⟩⟩
def rowR (a b c d : ℤ) : Raised := ⟨⟨a,b,true⟩,⟨c,d,true⟩⟩

def same (a b : FixedBox) := decide (a.lo = b.lo ∧ a.hi = b.hi ∧ a.ok = b.ok)

lemma same_eq {a b : FixedBox} (h : same a b) : a = b := by
  cases a;cases b;simp [same] at h
  obtain ⟨rfl,rfl,rfl⟩ := h;rfl

def Product.same (a b : Product) :=
  SignedProductGrid.same a.s b.s && SignedProductGrid.same a.m b.m &&
    SignedProductGrid.same a.reb b.reb

def Raised.same (a b : Raised) :=
  SignedProductGrid.same a.cubic b.cubic && SignedProductGrid.same a.quartic b.quartic

theorem Product.same_eq {a b : Product} (h : a.same b) : a = b := by
  simp only [Product.same,Bool.and_eq_true] at h
  exact Product.ext (SignedProductGrid.same_eq h.1.1)
    (SignedProductGrid.same_eq h.1.2) (SignedProductGrid.same_eq h.2)

theorem Raised.same_eq {a b : Raised} (h : a.same b) : a = b := by
  simp only [Raised.same,Bool.and_eq_true] at h
  exact Raised.ext (SignedProductGrid.same_eq h.1) (SignedProductGrid.same_eq h.2)

structure Block (j : ℕ) where
  prod : ℕ → Product
  high : ℕ → Raised
  checkedP : ∀ a < 220, prod a = productCell (320+j*220+a)
  checkedR : ∀ a < 14, high a = raisedCell (j*14+a)

def Block.direct (j : ℕ) : Block j :=
  ⟨fun a => productCell (320+j*220+a),fun a => raisedCell (j*14+a),fun _ _ => rfl,fun _ _ => rfl⟩

def checkP (j : ℕ) (f : ℕ → Product) :=
  (List.range 220).all fun a => (f a).same (productCell (320+j*220+a))

def checkR (j : ℕ) (f : ℕ → Raised) :=
  (List.range 14).all fun a => (f a).same (raisedCell (j*14+a))

def Block.of_check (j : ℕ) (f : ℕ → Product) (g : ℕ → Raised) (hf : checkP j f) (hg : checkR j g) :
    Block j :=
  ⟨f,g,fun a ha => Product.same_eq (List.all_eq_true.mp hf a (List.mem_range.mpr ha)),
    fun a ha => Raised.same_eq (List.all_eq_true.mp hg a (List.mem_range.mpr ha))⟩

variable (load : ∀ j, Block j)

def productAt (i : ℕ) :=
  if i < 320 then productCell i else (load ((i-320)/220)).prod ((i-320)%220)

def raisedAt (i : ℕ) := (load (i/14)).high (i%14)

lemma productAt_eq (i : ℕ) : productAt load i = productCell i := by
  rw [productAt]
  split
  · rfl
  exact (Block.checkedP _ _ (Nat.mod_lt _ (by decide : 0 < 220))).trans
    (congrArg productCell (by omega))

lemma raisedAt_eq (i : ℕ) : raisedAt load i = raisedCell i := by
  exact (Block.checkedR _ _ (Nat.mod_lt _ (by decide : 0 < 14))).trans
    (congrArg raisedCell (by omega))

def Product.hull (x y : Product) :=
  Product.mk (x.s.join y.s) (x.m.join y.m) (x.reb.join y.reb)

def Raised.hull (x y : Raised) :=
  Raised.mk (x.cubic.join y.cubic) (x.quartic.join y.quartic)

private lemma left {A : FixedBox} {x : ℝ} (h : A.Contains x) (B : FixedBox) :
    (A.join B).Contains x := by
  intro ok
  have he := h (Bool.and_eq_true_iff.mp ok).1
  have hs : 0 ≤ (FixedBox.S:ℝ) := by norm_num [FixedBox.S]
  exact ⟨le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left _ _)) hs) he.1,
    he.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hs)⟩

private lemma right {B : FixedBox} {x : ℝ} (h : B.Contains x) (A : FixedBox) :
    (A.join B).Contains x := by
  rw [show A.join B = B.join A by simp only [FixedBox.join,min_comm,max_comm,Bool.and_comm]]
  exact left h A

private lemma product_hull {a b : Product} (h : a.Mem p K m ∨ b.Mem p K m) :
    (a.hull b).Mem p K m := by
  rcases h with h|h
  · exact ⟨left h.s _,left h.m₂ _,left h.reb _⟩
  exact ⟨right h.s _,right h.m₂ _,right h.reb _⟩

private lemma raised_hull {a b : Raised} (h : a.Mem p K m ∨ b.Mem p K m) :
    (a.hull b).Mem p K m := by
  rcases h with h|h
  · exact ⟨left h.cubic _,left h.quartic _⟩
  exact ⟨right h.cubic _,right h.quartic _⟩

def collect {α : Type} (f : ℕ → α) (join : α → α → α) (lo : ℕ) : ℕ → α
  | 0 => f lo
  | k+1 => join (collect f join lo k) (f (lo+k+1))

private lemma collect_mem {α : Type} {f : ℕ → α} {join : α → α → α} {P : α → Prop}
    {x G : ℝ} (hG : 0 < G) (hf : ∀ j : ℕ, x ∈ Icc ((j:ℝ)/G) (((j:ℝ)+1)/G) → P (f j))
    (hj : ∀ {a b}, P a ∨ P b → P (join a b)) {lo hi : ℕ}
    (hz : x ∈ Icc ((lo:ℝ)/G) (((hi:ℝ)+1)/G)) : P (collect f join lo (hi-lo)) := by
  have hu : x ≤ ((lo:ℝ)+(↑(hi-lo:ℕ):ℝ)+1)/G :=
    hz.2.trans (div_le_div_of_nonneg_right (add_le_add_left
      (by exact_mod_cast (show hi ≤ lo+(hi-lo) by omega)) _) hG.le)
  have hl := hz.1
  clear hz
  generalize hi-lo = n at *
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at hu
    exact hf lo ⟨hl,hu⟩
  | succ n ih =>
    apply hj
    rcases le_total x (((lo:ℝ)+n+1)/G) with h|h
    · exact Or.inl (ih h)
    right
    apply hf
    push_cast at hu ⊢
    simp only [← add_assoc] at hu
    exact ⟨h,hu⟩

def productVia (lo hi : ℕ) := collect (productAt load) Product.hull lo (hi-lo)
def raisedVia (lo hi : ℕ) := collect (raisedAt load) Raised.hull lo (hi-lo)

theorem productVia_mem (g : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398) {lo hi : ℕ}
    (hz : z₀ ∈ Icc ((lo:ℝ)/60000) (((hi:ℝ)+1)/60000)) : (productVia load lo hi).Mem p K m := by
  refine collect_mem (P := fun a : Product => a.Mem p K m) (by norm_num : (0:ℝ) < 60000)
    ?_ product_hull hz
  intro i he
  rw [productAt_eq]
  exact productCell_mem g hp hu he

theorem raisedVia_mem (g : Law p K m) (hp : 321 ≤ p) (hu : p ≤ 398) {lo hi : ℕ}
    (hz : z₀ ∈ Icc ((lo:ℝ)/3333) (((hi:ℝ)+1)/3333)) : (raisedVia load lo hi).Mem p K m := by
  refine collect_mem (P := fun a : Raised => a.Mem p K m) (by norm_num : (0:ℝ) < 3333)
    ?_ raised_hull hz
  intro i he
  rw [raisedAt_eq]
  exact raisedCell_mem g hp hu he

end SphericalCovering.SignedProductGrid
