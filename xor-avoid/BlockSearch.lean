module
public import QuantumLower
/-! Exact reflections on nested blocks suffice for bounded multiplicity.
The state remains on the correlated diagonal. False matches are discarded
by refining the predicate, not by destructively measuring a flag. -/
@[expose] public section
namespace MissingWord.Quantum.Block
open Finset
open scoped Classical
noncomputable section
abbrev Wire (n : ℕ) := Fin n → Bool
abbrev Vec (n : ℕ) := Wire n → ℝ
variable {n j m w : ℕ}

def splitAt (h : m ≤ n) : Wire n ≃ Wire m × Wire (n-m) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le h).symm) (Equiv.refl Bool)).trans
    (Fin.appendEquiv m (n-m)).symm

theorem high (h : m≤n) (x : Wire n) (i : Fin (n-m)) :
    (splitAt h x).2 i = x ⟨m+i.val,by omega⟩ := rfl

def cell (w : ℕ) (x : Wire n) := univ.filter fun y : Wire n => ∀ i : Fin n,w ≤ i.val → y i=x i

theorem inside (w : ℕ) (x : Wire n) : x ∈ cell w x := mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩

theorem same {x y : Wire n} (h : y ∈ cell w x) : cell w y=cell w x := by
  ext z; simp only [cell,mem_filter,mem_univ,true_and]
  exact forall_congr' fun i => forall_congr' fun a => by rw [(mem_filter.mp h).2 i a]

theorem nested {x y : Wire n} (h : m≤w) (g : y ∈ cell m x) : y ∈ cell w x :=
  mem_filter.mpr ⟨mem_univ _,fun i a => (mem_filter.mp g).2 i (h.trans a)⟩

theorem sum_cell (h : m≤n) (x : Wire n) (f : Wire n → ℝ) :
    ∑ y ∈ cell m x,f y = ∑ a,f ((splitAt h).symm (a,(splitAt h x).2)) := by
  let g := fun a => (splitAt h).symm (a,(splitAt h x).2)
  have eq : cell m x = univ.image g := by
    ext y; constructor
    · intro hy
      have p : (splitAt h y).2 = (splitAt h x).2 := by
        funext i; rw [high,high]; exact (mem_filter.mp hy).2 _ (by simp)
      exact mem_image.mpr ⟨(splitAt h y).1,mem_univ _,by unfold g; rw [← p,Prod.mk.eta,Equiv.symm_apply_apply]⟩
    · intro hy; obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      let z : Fin (n-m) := ⟨i.val-m,by omega⟩
      have e : (splitAt h (g a)).2 z = (splitAt h x).2 z := by simp [g]
      rw [high,high] at e
      simpa only [z,Nat.add_sub_of_le hi,Fin.eta] using e
  rw [eq,sum_image (show Set.InjOn g ↑(univ : Finset (Wire m)) from fun _ _ _ _ e => congrArg Prod.fst ((splitAt h).symm.injective e))]

theorem cell_size (h : m≤n) (x : Wire n) : (cell m x).card=2^m := by
  have p := sum_cell h x (fun _ => 1); simp [Wire] at p; exact_mod_cast p

theorem all (x : Wire n) : cell n x = univ := by
  exact eq_univ_iff_forall.mpr fun _ => mem_filter.mpr ⟨mem_univ _,fun i h => (i.isLt.not_ge h).elim⟩

def mean (w : ℕ) (v : Vec n) (x : Wire n) := (∑ y ∈ cell w x,v y)/(cell w x).card

def reflect (w : ℕ) (v : Vec n) : Vec n := fun x => 2*mean w v x-v x

theorem reflected (w : ℕ) (v : Vec n) : reflect w (reflect w v)=v := by
  funext x
  have p : (0:ℝ) < (cell w x).card := by exact_mod_cast card_pos.mpr ⟨x,inside w x⟩
  have eq : ∑ y ∈ cell w x,reflect w v y = ∑ y ∈ cell w x,v y := by
    unfold reflect; rw [sum_sub_distrib]
    rw [sum_congr rfl (g := fun _ => 2*mean w v x) (fun y hy => by unfold mean; rw [same hy])]
    rw [sum_const,nsmul_eq_mul,mean]; field_simp; ring
  simp only [reflect] at eq
  simp only [reflect,mean] at eq ⊢
  rw [eq]; ring

theorem reflected_dot (h : m≤w) (x : Wire n) (v u : Vec n) :
    ∑ i ∈ cell w x, reflect m v i * u i = ∑ i ∈ cell w x,v i * reflect m u i := by
  let S := cell w x
  have avg (f g : Vec n) : ∑ i ∈ S,mean m f i*g i =
      ∑ i ∈ S,∑ j ∈ S,if j ∈ cell m i then f j*g i/(cell m i).card else 0 := by
    apply sum_congr rfl; intro i hi
    have s : cell m i ⊆ S := fun j hj => by
      unfold S at *; rw [← same hi]; exact nested h hj
    rw [sum_ite_mem,inter_eq_right.mpr s,mean,div_mul_eq_mul_div,div_eq_mul_inv,sum_mul,sum_mul]
    simp only [div_eq_mul_inv]
  have a : ∑ i ∈ S, mean m v i*u i = ∑ i ∈ S, mean m u i*v i := by
    rw [avg,avg,sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases b : j ∈ cell m i
    · have c : i ∈ cell m j := by rw [same b]; exact inside ..
      rw [ite_eq_left b,ite_eq_left c,same b,mul_comm]
    · have c : i ∉ cell m j := fun q => b (by rw [same q]; exact inside ..)
      rw [ite_eq_right b,ite_eq_right c]
  unfold S at a
  simp only [reflect,sub_mul,mul_sub,sum_sub_distrib,mul_assoc,mul_left_comm _ (2:ℝ),← mul_sum]
  simpa only [mul_comm (v _) (mean _ _ _)] using congrArg (fun t => 2*t-∑ i ∈ cell w x,v i*u i) a

inductive Program (n : ℕ) where
  | phase (f : Wire n → Prop)
  | mix (width : ℕ)
  | seq (a b : Program n)

namespace Program

def act : Program n → Vec n → Vec n
  | phase f,v => fun i => if f i then -v i else v i
  | mix a,v => reflect a v
  | seq a b,v => b.act (a.act v)

def rev : Program n → Program n
  | phase f => phase f
  | mix a => mix a
  | seq a b => seq b.rev a.rev

def span : Program n → ℕ
  | phase _ => 0
  | mix a => a
  | seq a b => max a.span b.span

theorem rev_span (p : Program n) : p.rev.span=p.span := by induction p <;> simp [rev,span, *, max_comm]

theorem cancel (p : Program n) (v : Vec n) : p.rev.act (p.act v)=v ∧ p.act (p.rev.act v)=v := by
  induction p generalizing v with
  | phase f => simp [rev,act,funext_iff]; intro i; split <;> simp
  | mix m => simp [rev,act,reflected]
  | seq a b i j => simp only [rev,act,(j _).1,(i _).1,(j _).2,(i _).2,and_self]

theorem dual (p : Program n) (h : p.span ≤ w) (x : Wire n) (v u : Vec n) :
    ∑ i ∈ cell w x,p.act v i*u i = ∑ i ∈ cell w x,v i*p.rev.act u i := by
  induction p generalizing v u with
  | phase f => apply sum_congr rfl; intro i _; simp only [rev,act]; split <;> ring
  | mix m => exact reflected_dot h x v u
  | seq a b i j => rw [rev,act,act,j (max_le_iff.mp h).2,i (max_le_iff.mp h).1]

theorem combine (p : Program n) (h : p.span ≤ w) (a v u : Vec n)
    (c : ∀ x,∀ y ∈ cell w x,a y=a x) :
    p.act (fun x => a x*v x-u x) = fun x => a x*p.act v x-p.act u x := by
  induction p generalizing v u with
  | phase f => funext x; simp only [act]; split <;> ring
  | mix m =>
    funext x; simp only [act,reflect,mean,sum_sub_distrib]
    rw [sum_congr rfl (g := fun y => a x*v y) (fun y hy => by rw [c x y (nested h hy)]),← mul_sum]; ring
  | seq p q i j => rw [act,i (max_le_iff.mp h).1,j (max_le_iff.mp h).2]; rfl

theorem unit (p : Program n) (h : p.span ≤ w) (x : Wire n) :
    ∑ i ∈ cell w x,(p.act (fun _ => 1) i)^2 = ((cell w x).card:ℝ) := by
  simp only [sq]; rw [dual p h x,(cancel ..).1]; simp
end Program

abbrev Marks (n : ℕ) := ℕ → Wire n → Prop

def width (n a j : ℕ) := min n (a*(j+1))

def circuit (a : ℕ) (f : Marks n) : ℕ → Program n
  | 0 => .mix 0
  | j+1 => let p := circuit a f j
           .seq (.seq p (.phase (f j))) (.seq p.rev (.seq (.mix (width n a j)) p))

theorem radius (a : ℕ) (f : Marks n) (j : ℕ) : (circuit a f j).span ≤ width n a j := by
  induction j with
  | zero => simp [circuit,Program.span]
  | succ j ih =>
    have e : width n a j ≤ width n a (j+1) := min_le_min_left _ (Nat.mul_le_mul_left _ (by omega))
    simp only [circuit,Program.span,Program.rev_span]; omega

def state (a : ℕ) (f : Marks n) (j : ℕ) := (circuit a f j).act fun _ => 1

theorem start (a : ℕ) (f : Marks n) : state a f 0 = fun _ => 1 := by
  funext i; simp only [state,circuit,Program.act,reflect,mean,sum_const,nsmul_eq_mul,mul_one]
  rw [cell_size (by omega : 0≤n)]; norm_num

def prob (a : ℕ) (f : Marks n) (j : ℕ) (i : Wire n) :=
  mean (width n a j) (fun x => if f j x then (state a f j x)^2 else 0) i

theorem bounds (a : ℕ) (f : Marks n) (j : ℕ) (i : Wire n) :
    0 ≤ prob a f j i ∧ prob a f j i ≤ 1 := by
  have p : (0:ℝ) < (cell (width n a j) i).card := by exact_mod_cast card_pos.mpr ⟨_,inside ..⟩
  rw [prob,mean,div_le_iff₀ p,one_mul]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => by split; exact sq_nonneg _; exact le_rfl) p.le
  · apply le_trans _ (Program.unit _ (radius a f j) i).le
    apply sum_le_sum; intro x _; split; exact le_rfl; exact sq_nonneg _

theorem recurrence (a : ℕ) (f : Marks n) (j : ℕ) (i : Wire n) :
    state a f (j+1) i = ((if f j i then 3 else 1)-4*prob a f j i)*state a f j i := by
  let p := circuit a f j
  let v := state a f j
  let w := width n a j
  let z := (Program.phase (f j)).act v
  let u := p.rev.act z
  have q (x : Wire n) : mean w u x = 1-2*prob a f j x := by
    have g := Program.dual p (radius a f j) x (fun _ => 1) z
    simp only [one_mul] at g
    have h (y : Wire n) : p.act (fun _ => 1) y * z y = (v y)^2-2*(if f j y then (v y)^2 else 0) := by
      change v y*(if f j y then -v y else v y) = _; split <;> ring
    simp only [h,sum_sub_distrib,← mul_sum] at g
    change (∑ y ∈ cell w x,(v y)^2)-2*(∑ y ∈ cell w x,if f j y then (v y)^2 else 0) = ∑ y ∈ cell w x,u y at g
    have e : ∑ y ∈ cell w x,(v y)^2 = (cell w x).card := Program.unit p (radius a f j) x
    have nn : (0:ℝ) < (cell w x).card := by exact_mod_cast card_pos.mpr ⟨_,inside ..⟩
    change _ = 1-2*((∑ y ∈ cell w x,if f j y then (v y)^2 else 0)/(cell w x).card)
    rw [mean,← g,e]; field_simp
  have l := Program.combine p (radius a f j) (fun x => 2*mean w u x) (fun _ => 1) u
    (by intro x y h; change y ∈ cell w x at h; unfold mean; rw [same h])
  have eq : p.act u=z := (Program.cancel p z).2
  change p.act (reflect w u) i = _
  have h : reflect w u = fun x => 2*mean w u x*1-u x := by funext; simp [reflect]
  rw [h,l,eq]; dsimp only; rw [q]
  change 2*(1-2*prob a f j i)*v i - (if f j i then -v i else v i) = _*v i
  split <;> ring

theorem peak (a : ℕ) (f : Marks n) (j : ℕ) (i : Wire n) : (state a f j i)^2 ≤ 9^j := by
  induction j with
  | zero => simp [start]
  | succ j ih =>
    rw [recurrence,mul_pow,pow_succ' (9:ℝ) j]
    apply mul_le_mul _ ih (sq_nonneg _) (by norm_num)
    obtain ⟨p,q⟩ := bounds a f j i; split <;> nlinarith

#print axioms Program.unit
#print axioms recurrence
#print axioms peak
end
end MissingWord.Quantum.Block
