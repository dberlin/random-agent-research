module
public import Play

/-! An advice slot need not store a stage number. It suffices to store the
final values on the union of the discovered patches: an earlier patch is
already in the baseline and, by disjointness, will not be overwritten. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset
open scoped Classical
variable {X Y K : Type} {n k b L T R s t : ℕ} {δ : ℝ}

abbrev Words (X : Type) (n : ℕ) := Fin n → Option X

def unpack : (n : ℕ) → Words X n → List X
  | 0,_ => []
  | n+1,w => match w 0 with
    | none => []
    | some x => x :: unpack n (fun i => w i.succ)

theorem encode (l : List X) (bound : l.length ≤ n) : ∃ w : Words X n, unpack n w = l := by
  induction n generalizing l with
  | zero => exact ⟨Fin.elim0,by simpa [unpack] using (List.length_eq_zero_iff.mp (by omega : l.length=0)).symm⟩
  | succ n ih =>
    cases l with
    | nil => exact ⟨fun _ => none,rfl⟩
    | cons x xs =>
      obtain ⟨w,e⟩ := ih xs (Nat.le_of_succ_le_succ bound)
      exact ⟨Fin.cons (some x) w,by simp [unpack,e]⟩

abbrev Note (X Y K : Type) := K × Transcript X Y × Finset (X × Y)

def allowed [Fintype X] [Fintype Y] [Fintype K] (s t L : ℕ) : Finset (Note X Y K) :=
  univ.image (fun v : K × Words (X × Y) t × Words (X × Y) (L*U s t) =>
    (v.1,unpack _ v.2.1,(unpack _ v.2.2).toFinset))

def aBits (n k t : ℕ) := k + 3*n*(t+1)
def bBits (n s t : ℕ) := 6*n*U s t

theorem note_bound [Fintype X] [Fintype Y] [Fintype K] (hn : 2 ≤ n)
    (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1)) (keys : Fintype.card K ≤ 2^k) :
    (allowed (X := X) (Y := Y) (K := K) s t L).card ≤ 2^(aBits n k t + bBits n s t*L) := by
  apply card_image_le.trans
  rw [card_univ]
  simp only [Words,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,Fintype.card_fin,x,y]
  have h : 2^n*2^(n+1)+1 ≤ 2^(3*n) := by
    rw [← pow_add]
    have c := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+(n+1)+1 ≤ 3*n by omega)
    rw [pow_succ] at c
    have := Nat.one_le_two_pow (n := n+(n+1)); omega
  apply (Nat.mul_le_mul keys (Nat.mul_le_mul (Nat.pow_le_pow_left h t) (Nat.pow_le_pow_left h (L*U s t)))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold aBits bBits
  nlinarith [Nat.zero_le (n*L*U s t)]

def amend (B : Table X Y) (S : Finset (X × Y)) : Table X Y :=
  fun x => if h : ∃ y, (x,y) ∈ S then h.choose else B x

theorem amend_eq (B F : Table X Y) (E : Finset X) (x : X) (e : x ∉ E → B x = F x) :
    amend B (E.image fun i => (i,F i)) x = F x := by
  unfold amend; split
  · rename_i h
    obtain ⟨i,_,a⟩ := mem_image.mp h.choose_spec
    exact (congrArg Prod.snd a).symm.trans (congrArg F (congrArg Prod.fst a))
  · rename_i h; exact e fun u => h ⟨F x,mem_image.mpr ⟨x,u,rfl⟩⟩

namespace Setup
variable [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] {P : Protocol X Y K R s t} (d : Setup P T δ)

def cells (b : ℕ) (w : Play P T) := (d.found w b).biUnion (d.change w.1)

def note (b : ℕ) (w : Play P T) : Note X Y K :=
  let F := d.final w.1
  (P.winner F,(P.tree (P.winner F)).run F,(d.cells b w).image (fun i => (i,F i)))

theorem fits {w : Play P T} (size : d.count b w ≤ L) : d.note b w ∈ allowed s t L := by
  let F := d.final w.1
  obtain ⟨x,hx⟩ := encode _ (P.short F)
  let S := (d.cells b w).image (fun i => (i,F i))
  have c : S.toList.length ≤ L*U s t := by
    rw [length_toList]
    apply card_image_le.trans
    apply (card_biUnion_le ..).trans
    apply (sum_le_sum (g := fun _ => U s t) fun i _ => (d.state w.1 i).D_size _).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ size
  obtain ⟨z,hz⟩ := encode _ c
  exact mem_image.mpr ⟨(P.winner F,x,z),mem_univ _,by simp only [hx,hz,toList_toFinset]; rfl⟩

def program (a : Note X Y K) (w : Play P T) (i : ℕ) :=
  let A := d.state w.1 i
  let v := w.2 A
  P.compare a.1 (A.key v) a.2.1 ((P.tree (A.key v)).run (A.tab v))

def simulated (a : Note X Y K) (w : Play P T) (i : ℕ) :=
  let A := d.state w.1 i
  A.patch (w.2 A) (amend A.base a.2.2)

def predict (b : ℕ) (a : Note X Y K) (j : ℕ) (w : Play P T) :=
  let Q := ((range T).filter (fun i => i ≤ j)).biUnion fun i =>
    (d.program a w i).next ((d.program a w i).hist (d.simulated a w i) b)
  if Q.card ≤ T*s then Q else ∅

theorem short (b : ℕ) (a : Note X Y K) (j : ℕ) (w : Play P T) : (d.predict b a j w).card ≤ T*s := by
  unfold predict; dsimp only; split
  · assumption
  · simp

theorem batch_size (lt : b < R) (a : Note X Y K) (j : ℕ) (w : Play P T) :
    (((range T).filter (fun i => i ≤ j)).biUnion fun i =>
      (d.program a w i).next ((d.program a w i).hist (d.simulated a w i) b)).card ≤ T*s := by
  have sz (i : ℕ) : ((d.program a w i).next ((d.program a w i).hist (d.simulated a w i) b)).card ≤ s := by
    let z := d.program a w i
    let B := d.simulated a w i
    have sub : z.next (z.hist B b) ⊆ z.seen B (b+1) := by rw [Program.seen]; exact subset_union_right
    exact (card_le_card (sub.trans (z.mono B lt))).trans (P.bounded ..)
  apply (card_biUnion_le ..).trans
  apply (sum_le_sum fun i _ => sz i).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))

theorem recover (w : Play P T) (b i j : ℕ) (ij : i ≤ j) (hj : j < T) :
    (d.program (d.note b w) (prior j w) i).next
      ((d.program (d.note b w) (prior j w) i).hist (d.simulated (d.note b w) (prior j w) i) b) =
      (d.test w i).next ((d.test w i).hist (d.table w i) b) := by
  have equal : d.state (prior j w).1 i = d.state w.1 i := d.same fun k h =>
    ite_eq_left (h.trans_le ij)
  have plan : d.program (d.note b w) (prior j w) i = d.test w i := by
    unfold program; rw [equal]; rfl
  rw [plan]
  apply congrArg
  symm
  apply Program.replay
  intro x hx
  have a : amend (d.state w.1 i).base (d.note b w).2.2 x = d.final w.1 x := by
    apply amend_eq
    intro miss
    exact (d.unchanged w.1 i T (ij.trans hj.le) x (fun k ik kt change =>
      miss (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr kt,i,ik,x,hx,change⟩,change⟩))).symm
  unfold simulated table
  rw [equal]
  simp only [Stage.patch,a]; rfl

theorem simulation (lt : b < R) (w : Play P T) :
    d.count (b+1) w ≤ d.count b w + d.process.discoveries (d.predict b (d.note b w)) w := by
  let q := d.predict b (d.note b w)
  let extra := (range T).filter (fun j => d.process.hit q j w)
  have e : d.found w (b+1) ⊆ d.found w b ∪ extra := by
    intro j h
    obtain ⟨m,i,ij,x,hx,hj⟩ := mem_filter.mp h
    rw [Program.seen] at hx
    rcases mem_union.mp hx with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨m,i,ij,x,u,hj⟩)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨m,x,?_,hj⟩
    change x ∈ d.predict b (d.note b w) j (prior j w)
    unfold predict; dsimp only; rw [ite_eq_left (d.batch_size lt _ j (prior j w))]
    have l := mem_range.mp m
    refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (ij.trans_lt l),ij⟩,?_⟩
    rw [d.recover w b i j ij l]; exact u
  exact (card_le_card e).trans (card_union_le ..)

theorem tail (hn : 2 ≤ n) (x : Fintype.card X = 2^n) (y : Fintype.card Y = 2^(n+1))
    (keys : Fintype.card K ≤ 2^k) (cap step : ℕ → ℕ) (grow : ∀ i < R, cap i + step i ≤ cap (i+1)) :
    prob d.law (fun w => cap R < d.count R w) ≤
      ∑ i ∈ range R, (2:ℝ)^(aBits n k t + bBits n s t*cap i)*
      ((T.choose (step i):ℝ)*((T:ℝ)*s*(100*δ))^step i) := by
  rw [prob_mass]
  have zero (w : Play P T) : d.count 0 w ≤ cap 0 := by simp [count,found,Program.seen,Touch]
  have z := d.process.cumulative_tail (by have := d.pos; positivity) R (fun i => allowed s t (cap i)) d.predict
    d.short d.count cap step zero grow
    (fun i hi w e => ⟨d.note i w,d.fits e,d.simulation hi w⟩)
  apply z.trans
  apply sum_le_sum
  intro i _
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (by have := d.pos; positivity)
  exact_mod_cast note_bound hn x y keys

theorem expectation (k : ℕ) : d.law.avg (fun w => d.count R w) ≤
    k + (T:ℝ)*prob d.law (fun w => k < d.count R w) := by
  unfold prob
  rw [← Law.scale,← d.law.const (k:ℝ),← Law.add]
  apply Law.mono
  intro w
  have l : d.count R w ≤ T := (card_filter_le ..).trans_eq (card_range _)
  by_cases h : k < d.count R w
  · rw [yes h,mul_one]; exact_mod_cast (by omega : d.count R w ≤ k+T)
  · rw [no h,mul_zero,add_zero]; exact_mod_cast le_of_not_gt h

#print axioms simulation
#print axioms tail
#print axioms expectation
end Setup
end JointProbes
