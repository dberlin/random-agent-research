module
public import Plane
public import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace CutSeparators

private theorem aff_comm (a b : Aff) : a + b = b + a :=
  congrArg₂ (fun x y => Aff.mk x y (a.c+b.c)) (add_comm a.a b.a) (add_comm a.b b.b) |>.trans
    (congrArg (Aff.mk (b.a+a.a) (b.b+a.b)) (add_comm a.c b.c))
private theorem aff_assoc (a b c : Aff) : a + b + c = a + (b + c) := by
  change Aff.mk (a.a+b.a+c.a) (a.b+b.b+c.b) (a.c+b.c+c.c) =
    Aff.mk (a.a+(b.a+c.a)) (a.b+(b.b+c.b)) (a.c+(b.c+c.c))
  simp only [add_assoc]
private theorem aff_zero (a : Aff) : a + 0 = a := by
  change Aff.mk (a.a+0) (a.b+0) (a.c+0) = a
  simp

namespace Expr
/-- A finite generating set: union at hull nodes and pairwise sum at
    Minkowski nodes. Convexifying once at the end gives the same polytope. -/
def Gen : Expr → Aff → Prop
  | leaf a, v => v = a
  | plus l r, v => ∃ a b, l.Gen a ∧ r.Gen b ∧ v = a+b
  | min l r, v => l.Gen v ∨ r.Gen v

def size : Expr → ℕ
  | leaf _ => 1
  | min l r | plus l r => l.size + r.size

theorem size_pos (e : Expr) : 0 < e.size := by
  induction e <;> simp only [size] <;> omega

private theorem estimates (e : Expr) : e.depth < e.size ∧ e.count < e.size := by
  induction e <;> simp only [size, depth, count] <;> omega

private theorem some_gen (e : Expr) : ∃ a, e.Gen a := by
  induction e with
  | leaf a => exact ⟨a,rfl⟩
  | min l r il _ => obtain ⟨a,h⟩ := il; exact ⟨a,Or.inl h⟩
  | plus l r il ir =>
    obtain ⟨a,h⟩ := il; obtain ⟨b,k⟩ := ir
    exact ⟨a+b,a,b,h,k,rfl⟩

/-- `e = (f + g) ∪ h`, where `g` records the summands on the path from
    the chosen subtree, and `h` replaces the subtree by one of its points. -/
private def Decomp (e : Expr) (t : ℕ) : Prop :=
  ∃ f g h : Expr, t ≤ f.size ∧ f.size < 2*t ∧ g.size + f.size ≤ e.size + 1 ∧
    h.size + f.size ≤ e.size + 1 ∧ ∀ v, e.Gen v ↔ ((f.plus g).min h).Gen v

private theorem top (e : Expr) {t : ℕ} (lo : t ≤ e.size) (hi : e.size < 2*t) : Decomp e t := by
  obtain ⟨a,ha⟩ := some_gen e
  refine ⟨e,.leaf 0,.leaf a,lo,hi,by simp [size, Nat.add_comm],by simp [size, Nat.add_comm],?_⟩
  intro v
  simp only [Gen]
  constructor
  · exact fun hv => Or.inl ⟨v,0,hv,rfl,(aff_zero v).symm⟩
  · rintro (⟨x,_,hx,rfl,rfl⟩ | rfl)
    · rwa [aff_zero]
    · exact ha

private theorem swap {e e' : Expr} {t : ℕ} (h : Decomp e t) (s : e.size = e'.size)
    (p : ∀ v, e'.Gen v ↔ e.Gen v) : Decomp e' t := by
  obtain ⟨f,g,z,l,u,a,b,c⟩ := h
  exact ⟨f,g,z,l,u,s ▸ a,s ▸ b,fun v => (p v).trans (c v)⟩

private theorem liftPlus {e : Expr} {t : ℕ} (d : Decomp e t) (r : Expr) : Decomp (e.plus r) t := by
  obtain ⟨f,g,h,l,u,a,b,c⟩ := d
  refine ⟨f,g.plus r,h.plus r,l,u,by simp only [size]; omega,by simp only [size]; omega,?_⟩
  intro v
  simp only [Gen, c]
  constructor
  · rintro ⟨x,y,(⟨z,w,hz,hw,rfl⟩|hx),hy,rfl⟩
    · exact Or.inl ⟨z,w+y,hz,⟨w,y,hw,hy,rfl⟩,aff_assoc _ _ _⟩
    · exact Or.inr ⟨x,y,hx,hy,rfl⟩
  · rintro (⟨z,_,hz,⟨w,y,hw,hy,rfl⟩,rfl⟩|⟨x,y,hx,hy,rfl⟩)
    · exact ⟨z+w,y,Or.inl ⟨z,w,hz,hw,rfl⟩,hy,(aff_assoc _ _ _).symm⟩
    · exact ⟨x,y,Or.inr hx,hy,rfl⟩

private theorem liftMin {e : Expr} {t : ℕ} (d : Decomp e t) (r : Expr) : Decomp (e.min r) t := by
  obtain ⟨f,g,h,l,u,a,b,c⟩ := d
  exact ⟨f,g,h.min r,l,u,by simp only [size]; omega,by simp only [size]; omega,
    fun v => by simp only [Gen,c,or_assoc]⟩

private theorem splitFormula (e : Expr) (t : ℕ) (ht : 0 < t) (lo : t ≤ e.size) : Decomp e t := by
  induction e with
  | leaf a => exact top _ lo (by rw [size]; omega)
  | plus l r il ir =>
    by_cases a : t ≤ l.size
    · exact liftPlus (il a) r
    by_cases b : t ≤ r.size
    · apply swap (liftPlus (ir b) l) (by simp [size, Nat.add_comm])
      intro v; rw [Gen,Gen]
      constructor <;> rintro ⟨x,y,hx,hy,rfl⟩ <;> exact ⟨y,x,hy,hx,aff_comm x y⟩
    exact top _ lo (by rw [size]; omega)
  | min l r il ir =>
    by_cases a : t ≤ l.size
    · exact liftMin (il a) r
    by_cases b : t ≤ r.size
    · exact swap (liftMin (ir b) l) (by simp [size, Nat.add_comm]) (fun v => by simp [Gen,or_comm])
    exact top _ lo (by rw [size]; omega)

private theorem scale {m n : ℕ} (h : 6*m ≤ 5*n) : 3*m^8 ≤ n^8 := by
  have a := Nat.pow_le_pow_left h 8
  rw [mul_pow, mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^8 by decide)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 5^8*3 ≤ 6^8 by decide)).trans a

theorem balance (e : Expr) : ∃ r : Expr, r.size ≤ e.size^8 ∧ 2^r.depth ≤ e.size^8 ∧
    ∀ v, e.Gen v ↔ r.Gen v := by
  by_cases small : e.size ≤ 5
  · have h := estimates e
    have pos := size_pos e
    refine ⟨e,?_,?_,fun _ => Iff.rfl⟩
    · interval_cases e.size <;> decide
    · have bound : 2^e.depth ≤ 2^(e.size-1) :=
        Nat.pow_le_pow_right (by decide) (show e.depth ≤ e.size-1 by omega)
      apply bound.trans
      interval_cases e.size <;> decide
  obtain ⟨f,g,h,lo,hi,sg,sh,gen⟩ := splitFormula e ((e.size+2)/3) (by omega) (by omega)
  have lf : 6*f.size ≤ 5*e.size := by omega
  have lg : 6*g.size ≤ 5*e.size := by omega
  have lh : 6*h.size ≤ 5*e.size := by omega
  obtain ⟨a,sa,da,ga⟩ := balance f
  obtain ⟨b,sb,db,gb⟩ := balance g
  obtain ⟨c,sc,dc,gc⟩ := balance h
  have af := scale lf
  have ag := scale lg
  have ah := scale lh
  refine ⟨(a.plus b).min c,by simp only [size]; omega,?_,?_⟩
  · rw [depth,depth,pow_succ]
    simp only [max_def]; split_ifs <;> omega
  · intro v
    rw [gen]
    simp only [Gen,ga,gb,gc]
termination_by e.size
decreasing_by all_goals omega

theorem balance_count (e : Expr) : ∃ r : Expr, r.count * 2^r.depth ≤ e.size^16 ∧
    ∀ v, e.Gen v ↔ r.Gen v := by
  obtain ⟨r,hs,hd,hg⟩ := balance e
  exact ⟨r, (Nat.mul_le_mul ((estimates r).2.le.trans hs) hd).trans
    (by rw [← pow_add]), hg⟩
end Expr
end CutSeparators
