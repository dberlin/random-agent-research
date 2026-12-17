module
public import Eligibility

/-! The address process, including its conditional distribution given the
complete past, is generated from independent finite arrays. -/
@[expose] public section
noncomputable section
namespace JointProbes.Linear
open Separate Finset
open scoped Classical
variable {X Y K : Type} {R s t T : ℕ} {δ : ℝ} {P : Protocol X Y K R s t}
variable [Fintype X] [Fintype Y] [Fintype K] [Nonempty K]

abbrev Source (P : Protocol X Y K R s t) := ∀ w : World P, w.core.V
abbrev Input (P : Protocol X Y K R s t) (T : ℕ) := Fin T → Source P
abbrev Outcome (P : Protocol X Y K R s t) (T : ℕ) := Input P T × Source P

structure Scheme (P : Protocol X Y K R s t) (T : ℕ) (δ : ℝ) [Fintype X] where
  start : Table X Y
  tp : 0<T
  pos : 0<δ
  tiny : (U s t:ℝ)*δ ≤ 0.000001
  many : (pool s:ℝ)*U s t*δ ≤ 0.000001
  cost : (T:ℝ)*U s t*δ ≤ 0.000001
  room : (t:ℝ)*δ+6*T*U s t+3*(T:ℝ)^2*(U s t:ℝ)^2 < Fintype.card X*δ

namespace Scheme
variable (d : Scheme P T δ)

def votes (w : World P) := w.law d.pos

def draw (w : World P) :=
  if h : 0.01 ≤ prob (d.votes w) (w.elite d.pos) then
    given (d.votes w) (w.elite d.pos) (by linarith)
  else d.votes w

theorem spread (w : World P) (B : Finset X) :
    prob (d.draw w) (fun v => B ⊆ w.core.D v) ≤ (100*δ)^B.card := by
  rcases B.eq_empty_or_nonempty with e|ne
  · simp [e,prob,Law.const]
  unfold draw; split
  · rename_i h
    let E := w.elite d.pos
    let P := fun v => B ⊆ w.core.D v
    have z := (given_prob (d.votes w) E (by linarith : 0 < prob (d.votes w) E) P).le.trans
      ((prob_mono _ (fun _ e => e.2)).trans (w.spread d.pos B))
    have u : (100:ℝ) ≤ 100^B.card := le_self_pow₀ (by norm_num) (card_pos.mpr ne).ne'
    rw [mul_pow]
    have a := prob_nn (given (d.votes w) E (by linarith : 0 < prob (d.votes w) E)) P
    apply le_trans _ (mul_le_mul_of_nonneg_right u (pow_nonneg d.pos.le _))
    change prob (given (d.votes w) E _) P ≤ _
    change 0.01 ≤ prob (d.votes w) E at h
    nlinarith
  · exact (w.spread d.pos B).trans (pow_le_pow_left₀ d.pos.le (by linarith [d.pos]) _)

def voters := independent d.votes
def choices := independent (fun _ : Fin T => independent d.draw)
def law := tensor d.choices d.voters

def state (a : Input P T) : ℕ → World P
  | 0 => ⟨⟨d.start,∅⟩,∅⟩
  | i+1 => if hi : i<T then (state a i).step d.pos T (a ⟨i,hi⟩ (state a i)) else state a i

def move (a : Input P T) (i : ℕ) : (d.state a i).core.V :=
  if hi : i<T then a ⟨i,hi⟩ (d.state a i) else (d.state a i).core.initial

def D (a : Input P T) (i : ℕ) := (d.state a i).core.D (d.move a i)
def baseline (a : Input P T) (i : ℕ) := (d.state a i).core.base
def fixed (a : Input P T) (i : ℕ) := (d.state a i).core.fixed
def final (a : Input P T) := d.baseline a T

variable {i j : ℕ} {a : Input P T}

theorem step (a : Input P T) (h : i<T) : d.state a (i+1) =
    (d.state a i).step d.pos T (d.move a i) := by rw [state,move,dite_eq_left h,dite_eq_left h]

theorem progress (ha : 0 < d.choices.wt a) (hi : i < T) (h : (d.state a i).Evidence T i δ) :
    (d.state a i).allows (d.D a i) ∧ (d.state a i).elite d.pos (d.move a i) := by
  let w := d.state a i
  let v := d.move a i
  have valid : 0 < (d.draw w).wt v := by
    unfold v move; rw [dite_eq_left hi]
    exact factor d.draw _ w (factor (fun _ : Fin T => independent d.draw) a ⟨i,hi⟩ ha)
  have e := w.enough d.pos d.tiny hi h d.room
  unfold draw votes at valid
  rw [dite_eq_left e] at valid
  refine ⟨w.legal d.pos ?_,given_support _ _ _ v valid⟩
  by_contra! u
  have z : (w.law d.pos).wt v = 0 := le_antisymm u ((w.law d.pos).pos v)
  simp [given,z] at valid

theorem valid (ha : 0 < d.choices.wt a) (hi : i<T) :
    (d.state a i).allows (d.D a i) ∧ (d.state a i).elite d.pos (d.move a i) := by
  apply d.progress ha hi
  induction i with
  | zero =>
    refine ⟨by simp [state],fun S _ _ => ?_⟩
    have e : (d.state a 0).blocked S = ∅ := by ext; simp [state,World.blocked,World.allows]
    simp [e]
  | succ i ih =>
    have l : i<T := by omega
    rw [d.step a l]
    exact (d.state a i).advance d.pos (d.progress ha l (ih l)).1 l (ih l)

theorem mono (a : Input P T) : Monotone (d.fixed a) := by
  apply monotone_nat_of_le_succ
  intro i; unfold fixed; rw [state]; split
  · exact subset_union_left.trans subset_union_left
  · exact Subset.refl _

theorem lock (a : Input P T) (h : i<T) : d.D a i ⊆ d.fixed a (i+1) := by
  intro x hx
  let A := (d.state a i).core
  have xq := A.sub _ hx
  have z : δ ≤ 1 := by
    have h : (1:ℝ) ≤ U s t := by exact_mod_cast (show 1 ≤ U s t by unfold U; omega)
    nlinarith [d.tiny,d.pos]
  unfold fixed; rw [d.step a h]
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z.trans ?_⟩)
  let p := d.votes (d.state a i)
  exact (p.const 1).symm.le.trans (p.mono fun r =>
    (yes (show x ∈ A.W (d.move a i) r from mem_union_left _ (mem_union_left _ xq))).symm.le)

theorem disjoint (a : Input P T) (i j : ℕ) (x : X) (l : x ∈ d.D a i) (r : x ∈ d.D a j) : i=j := by
  have live (k : ℕ) (h : x ∈ d.D a k) : k<T := by
    by_contra ne; simp [D,move,ne,Stage.D_empty] at h
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim ((d.state a j).core.free _ r (d.mono a e (d.lock a (live i l) l)))
  · exact e
  · exact False.elim ((d.state a i).core.free _ l (d.mono a e (d.lock a (live j r) r)))

theorem unchanged (a : Input P T) (i : ℕ) (hi : i≤T) (x : X)
    (avoid : ∀ j, i ≤ j → j<T → x ∉ d.D a j) : d.final a x = d.baseline a i x := by
  suffices h : ∀ j, i ≤ j → j ≤ T → d.baseline a j x = d.baseline a i x from h T hi le_rfl
  intro j l; induction j,l using Nat.le_induction with
  | base => exact fun _ => rfl
  | succ j h ih =>
    intro hj
    have e := ih (by omega)
    unfold baseline at *; rw [d.step a hj]
    exact (ite_eq_right (avoid j h hj)).trans e

def tail (a : Input P T) (i : ℕ) := ((range T).filter fun j => i ≤ j).biUnion (d.D a)

theorem tail_step (a : Input P T) (hi : i<T) : d.tail a i = d.D a i ∪ d.tail a (i+1) := by
  ext x; simp only [tail,mem_biUnion,mem_filter,mem_range,mem_union]
  constructor
  · rintro ⟨j,⟨h,l⟩,u⟩; rcases l.eq_or_lt with rfl|z
    · exact Or.inl u
    · exact Or.inr ⟨j,⟨h,z⟩,u⟩
  · rintro (u|⟨j,⟨h,l⟩,u⟩)
    · exact ⟨i,⟨hi,le_rfl⟩,u⟩
    · exact ⟨j,⟨h,by omega⟩,u⟩

theorem tail_size (a : Input P T) (i : ℕ) : (d.tail a i).card ≤ T*U s t := by
  apply (card_biUnion_le ..).trans
  apply (sum_le_sum (g := fun _ => U s t) fun j _ => (d.state a j).core.D_size _).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_filter_le ..).trans_eq (card_range _))

theorem future (ha : 0 < d.choices.wt a) (hi : i<T) :
    (d.state a i).allows (d.tail a (i+1)) ∧ (d.state a i).good d.pos T (d.tail a (i+1)) := by
  have b (j : ℕ) (l : j ≤ T) : (d.state a j).allows (d.tail a j) := by
    induction l using Nat.decreasingInduction with
    | self =>
      have e : d.tail a T = ∅ := by ext; simp only [tail,mem_biUnion,mem_filter,mem_range,notMem_empty,iff_false]; rintro ⟨_,⟨h,k⟩,_⟩; omega
      rw [e]; exact World.empty _
    | of_succ j hj ih =>
      rw [d.step a hj,(d.state a j).step_iff d.pos (d.valid ha hj).1] at ih
      rw [d.tail_step a hj]; exact ih.1
  have g := b (i+1) hi
  rw [d.step a hi,(d.state a i).step_iff d.pos (d.valid ha hi).1] at g
  exact ⟨(d.state a i).down g.1 subset_union_right,g.2⟩

def prior (i : ℕ) (w : Outcome P T) : Outcome P T :=
  (fun j => if j.val < i then w.1 j else fun A => A.core.initial,w.2)

theorem same {a b : Input P T} (eq : ∀ j : Fin T, j.val < i → a j = b j) :
    d.state a i = d.state b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,state,ih (fun j h => eq j (by omega))]; split
    · rename_i hi; rw [eq ⟨i,hi⟩ (by simp)]
    · rfl

omit [Fintype X] [Fintype Y] in
theorem prior_agree {w u : Outcome P T} (e : prior i w = prior i u) (j : Fin T) (lt : j.val < i) :
    w.1 j = u.1 j := by simpa only [prior,ite_eq_left lt] using congrFun (congrArg Prod.fst e) j

theorem conditional (hi : i<T) (h : Outcome P T) (S : Finset X) :
    mass d.law.wt (fun w => S ⊆ d.D w.1 i ∧ prior i w = h) ≤
      (100*δ)^S.card*mass d.law.wt (fun w => prior i w = h) := by
  rw [← prob_mass,← prob_mass,prob,prob,law,tensor_avg,tensor_avg,← Law.scale,choices,
    refresh (fun _ : Fin T => independent d.draw) ⟨i,hi⟩]
  apply Law.mono; intro a
  rw [Law.swap,← Law.scale]
  apply Law.mono; intro b
  let j : Fin T := ⟨i,hi⟩
  let A := d.state a i
  have eq (v : Source P) : prior i (Function.update a j v,b) = prior i (a,b) := by
    unfold prior; congr 1; funext k; split
    · rename_i hk
      exact Function.update_of_ne (show k ≠ j from fun e => (by subst k; exact lt_irrefl _ hk)) _ _
    · rfl
  have c (v : Source P) : d.D (Function.update a j v) i = A.core.D (v A) := by
    have z : d.state (Function.update a j v) i = A := d.same fun k hk =>
      Function.update_of_ne (show k ≠ j from fun e => (by subst k; exact lt_irrefl _ hk)) _ _
    unfold D move; rw [dite_eq_left hi,Function.update_self,z]
  simp only [show (⟨i,hi⟩ : Fin T) = j from rfl,c,eq]
  by_cases h₀ : prior i (a,b) = h
  · simp only [h₀,and_true,yes,mul_one]
    exact (marginal d.draw A (fun v => probe (S ⊆ A.core.D v))).le.trans (d.spread A S)
  · simp [h₀,Law.const]

def process : Process (Outcome P T) (Outcome P T) X T (100*δ) where
  weight := d.law.wt
  nonneg := d.law.pos
  total := by simpa [mass] using d.law.total
  past := prior
  patch i w := d.D w.1 i
  readable i j lt hj w u eq := by
    have hi := lt.trans hj
    have same := prior_agree eq
    constructor
    · apply Prod.ext
      · funext k; simp only [prior]; split
        · rename_i hk; exact same k (hk.trans lt)
        · rfl
      · have e := congrArg Prod.snd eq; exact e
    · unfold D move
      rw [dite_eq_left hi,dite_eq_left hi,same ⟨i,hi⟩ lt,d.same (i := i) (fun k hk => same k (hk.trans lt))]
  marginal _ hi h x := by simpa only [singleton_subset_iff,card_singleton,pow_one] using d.conditional hi h {x}

theorem all_sets : d.process.SpreadBound := fun _ h => d.conditional h

def test (w : Outcome P T) (i : ℕ) := (d.state w.1 i).core.survey (d.final w.1) (w.2 (d.state w.1 i))
def table (w : Outcome P T) (i : ℕ) := (d.state w.1 i).core.patch (w.2 (d.state w.1 i)) (d.final w.1)
def seen (w : Outcome P T) (i b : ℕ) := (d.test w i).seen (d.table w i) b

def found (w : Outcome P T) (b : ℕ) := (range T).biUnion fun j =>
  (d.D w.1 j).filter fun x => ∃ i ≤ j, x ∈ d.seen w i b

def count (b : ℕ) (w : Outcome P T) := (d.found w b).card

theorem max_count (w : Outcome P T) (b : ℕ) : d.count b w ≤ T*U s t := by
  refine (card_le_card ?_).trans (d.tail_size w.1 0)
  intro x hx; obtain ⟨j,h,z⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨h,Nat.zero_le _⟩,(mem_filter.mp z).1⟩

theorem upgrade (ha : 0 < d.choices.wt a) (hi : i<T)
    (miss : ¬ Touch (P.privateRows (d.final a) (P.winner (d.final a))) (d.D a i)) :
    0.004 ≤ prob d.voters (fun b => Touch (d.seen (a,b) i R) (d.D a i)) := by
  let w := d.state a i
  let A := w.core
  let L := d.tail a (i+1)
  let v := d.move a i
  let F := d.final a
  have no : ¬ Touch L (d.fixed a (i+1)) := by
    rintro ⟨x,h,u⟩
    obtain ⟨j,b,c⟩ := mem_biUnion.mp h
    exact (d.state a j).core.free _ c (d.mono a (mem_filter.mp b).2 u)
  unfold fixed at no; rw [d.step a hi] at no
  have late : A.Later v F L := by
    refine ⟨?_,fun x h => ?_,miss⟩
    · intro x hx
      exact d.unchanged a i hi.le x (fun j l _ e => (d.state a j).core.free _ e (d.mono a l hx))
    · have e := d.unchanged a (i+1) hi x (fun j hj hT m =>
        h (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hT,hj⟩,m⟩))
      unfold baseline at e; rw [d.step a hi] at e
      exact e
  have q : (L.card:ℝ)*δ ≤ 0.000001 := by
    have c : (L.card:ℝ) ≤ (T:ℝ)*U s t := by exact_mod_cast d.tail_size a (i+1)
    exact (mul_le_mul_of_nonneg_right c d.pos.le).trans d.cost
  have heavy : ¬ Touch L (A.heavy (d.votes w) δ) := by
    rintro ⟨x,h,u⟩; exact no ⟨x,h,mem_union_left _ (mem_union_right _ u)⟩
  have loc : ¬ Touch L (A.localHeavy (d.votes w) δ v) := by
    rintro ⟨x,h,u⟩; exact no ⟨x,h,mem_union_right _ u⟩
  have future := d.future ha hi
  have pool := A.pooling_with (w.cap d.pos) d.pos.le
    (w.future_limit d.pos d.tp future.2 (d.tail_size a (i+1)) future.1)
    d.tiny d.many q loc heavy (d.valid ha hi).2 late
  let hit := fun r => Touch ((A.survey F r).seen (A.patch r F) R) (A.D v)
  exact (pool.trans (prob_mono _ fun _ h => h.1)).trans_eq
    (marginal d.votes w (fun r => probe (hit r))).symm

private theorem number (S : Finset ℕ) (E : ℕ → Prop) :
    (∑ i ∈ S, probe (E i)) = ((S.filter E).card:ℝ) := sum_boole E S

theorem discovery : 0.004*((T:ℝ)-t) ≤ d.law.avg (fun w => d.count R w) := by
  rw [law,tensor_avg]
  refine (d.choices.const _).symm.le.trans (support_mono _ fun a ha => ?_)
  let path := P.privateRows (d.final a) (P.winner (d.final a))
  let touched := fun i => Touch path (d.D a i)
  let S := (range T).filter fun i => ¬ touched i
  have card (Z : Finset ℕ) (p : Finset X) (h : ∀ i ∈ Z, Touch p (d.D a i)) : Z.card ≤ p.card := by
    have existsRow (i : Z) : ∃ x : p, x.val ∈ d.D a i.val := by
      obtain ⟨x,m,u⟩ := h i.val i.property; exact ⟨⟨x,m⟩,u⟩
    choose row hr using existsRow
    have inj : Function.Injective row := fun i j e => Subtype.ext
      (d.disjoint a i.val j.val _ (e ▸ hr i) (hr j))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective row inj
  have c : T ≤ S.card+t := by
    have u : ((range T).filter touched).card + S.card = T := by
      exact (card_filter_add_card_filter_not touched).trans (card_range _)
    have z := (card ((range T).filter touched) path fun _ h => (mem_filter.mp h).2).trans (P.small _)
    omega
  have le : (T:ℝ) ≤ S.card+(t:ℝ) := by exact_mod_cast c
  let hits := fun i b => Touch (d.seen (a,b) i R) (d.D a i)
  have z : (∑ _i ∈ S, (0.004:ℝ)) ≤ ∑ i ∈ S, prob d.voters (hits i) :=
    sum_le_sum fun _ hi => d.upgrade ha (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  simp only [sum_const,nsmul_eq_mul,prob] at z
  rw [← avg_sum d.voters S (fun i b => probe (hits i b))] at z
  apply le_trans (by linarith : 0.004*((T:ℝ)-t) ≤ S.card*(0.004:ℝ))
  refine z.trans (d.voters.mono fun b => ?_)
  rw [number S (fun i => hits i b)]
  apply Nat.cast_le.mpr
  apply card
  intro i hi
  obtain ⟨m,x,h,u⟩ := mem_filter.mp hi
  exact ⟨x,mem_biUnion.mpr ⟨i,(mem_filter.mp m).1,mem_filter.mpr ⟨u,i,le_rfl,h⟩⟩,u⟩

#print axioms all_sets
#print axioms discovery
end Scheme
end JointProbes.Linear
