module

public import ExteriorConeOuter
public import ExteriorConeSlab
public import ExteriorConeBank

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
open Laurent Finset

/-- Keep the radial modes separate. The two inner frequencies are packed
jointly, so their cancellations are retained across the entire stencil. -/
abbrev Band := ℕ → Laurent 25 127

def near (p : Band) : Band := fun i => p (i+1) + p (if i = 0 then 1 else i-1)
def times (a : Laurent 25 127) (p : Band) : Band := fun i => a * p i

def charge (n : ℕ) (p : Band) : ℚ :=
  (p 0).charge + 2*Z.Bank.total (fun i => (p (i+1)).charge) n

noncomputable section
variable {u v z w : ℂ} {X : ℝ} {p q : Band} {n : ℕ}

def Realizes (u v : ℂ) (X : ℝ) (n : ℕ) (p : Band) (z : ℂ) : Prop :=
  ∃ c : ℕ → ℂ, (∀ i, Eval u v (p i) (c i)) ∧ (∀ i, n < i → c i = 0) ∧ Outer.eval n X c = z

namespace Realizes

lemma zero (u v : ℂ) (X : ℝ) (n : ℕ) : Realizes u v X n 0 0 := by
  refine ⟨fun _ => 0,fun _ => eval_zero _ _,fun _ _ => rfl,?_⟩
  simp [Outer.eval]

lemma add (hp : Realizes u v X n p z) (hq : Realizes u v X n q w) :
    Realizes u v X n (p+q) (z+w) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  obtain ⟨d,hd,ed,rfl⟩ := hq
  refine ⟨fun i => c i+d i,fun i => (hc i).add (hd i),fun i hi => by simp [ec i hi,ed i hi],?_⟩
  simp only [Outer.eval,add_mul,sum_add_distrib]
  ring

lemma sub (hp : Realizes u v X n p z) (hq : Realizes u v X n q w) :
    Realizes u v X n (p-q) (z-w) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  obtain ⟨d,hd,ed,rfl⟩ := hq
  refine ⟨fun i => c i-d i,fun i => (hc i).sub (hd i),fun i hi => by simp [ec i hi,ed i hi],?_⟩
  simp only [Outer.eval,sub_mul,sum_sub_distrib]
  ring

lemma times {a : Laurent 25 127} (hp : Realizes u v X n p z) (ha : Eval u v a w) :
    Realizes u v X n (Slab.times a p) (w*z) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  refine ⟨fun i => w*c i,fun i => ha.mul (hc i),fun i hi => by simp [ec i hi],?_⟩
  simp only [Outer.eval,mul_assoc,← mul_sum]
  ring

lemma up (hp : Realizes u v X n p z) : Realizes u v X (n+1) p z := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  refine ⟨c,hc,fun i hi => ec i (by omega),?_⟩
  rw [Outer.eval,Outer.eval,sum_range_succ,ec _ (Nat.lt_succ_self n),zero_mul,add_zero]

lemma near (hp : Realizes u v X n p z) :
    Realizes u v X (n+1) (Slab.near p) (2*(X:ℂ)*z) := by
  obtain ⟨c,hc,ec,rfl⟩ := hp
  refine ⟨Outer.near c,fun i => (hc _).add (hc _),?_,Outer.eval_near X c ec⟩
  intro i hi
  simp only [Outer.near,ite_eq_right (by omega : i ≠ 0),ec (i+1) (by omega),ec (i-1) (by omega),add_zero]

private lemma entry_bound {b : Laurent 25 127} (h : Eval u v b z) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖z‖ ≤ (b.charge:ℝ) := by
  obtain ⟨hd,r,hr,he⟩ := h
  have hb := hr.bound hu hv
  rw [he,norm_mul,norm_mul,norm_mul,norm_pow,norm_pow,hu,hv,one_pow,one_pow,mul_one,mul_one,
    Complex.norm_natCast] at hb
  unfold Laurent.charge
  push_cast
  exact (le_div_iff₀ (by positivity)).mpr hb

theorem bound (hp : Realizes u v X n p z) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : |X| ≤ 1) :
    ‖z‖ ≤ (charge n p:ℝ) := by
  obtain ⟨c,hc,_,rfl⟩ := hp
  rw [charge,Z.Bank.total_eq]
  push_cast
  exact (Outer.norm_eval n c hx).trans (add_le_add (entry_bound (hc 0) hu hv)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => entry_bound (hc (i+1)) hu hv) (by norm_num)))

end Realizes
end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Slab
