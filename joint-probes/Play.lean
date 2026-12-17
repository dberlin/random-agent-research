module
public import Pooling

/-! Restriction histories. Randomness for unused states may be sampled in
advance. A single independent voter array suffices, because discovery is
bounded from below one stage at a time, by linearity of expectation. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset
open scoped Classical
variable {I B X Y K : Type} {R s t T : ℕ} {δ : ℝ}

section Laws
variable [Fintype I] [Fintype B] {Z : I → Type} [∀ i, Fintype (Z i)]

def tensor (p : Law I) (q : Law B) : Law (I × B) where
  wt x := p.wt x.1*q.wt x.2
  pos x := mul_nonneg (p.pos _) (q.pos _)
  total := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,q.total,mul_one,p.total]

theorem tensor_avg (p : Law I) (q : Law B) (f : I × B → ℝ) :
    (tensor p q).avg f = p.avg (fun i => q.avg (fun b => f (i,b))) := by
  unfold Law.avg; rw [Fintype.sum_prod_type]; simp only [tensor,mul_sum,mul_assoc]

variable [DecidableEq I]
def independent (p : ∀ i, Law (Z i)) : Law ((i : I) → Z i) where
  wt x := ∏ i, (p i).wt (x i)
  pos x := prod_nonneg fun i _ => (p i).pos _
  total := by rw [← Fintype.prod_sum (fun i => (p i).wt)]; simp [Law.total]

theorem factor (p : ∀ i, Law (Z i)) (x : ∀ i, Z i) (i : I) (pos : 0 < (independent p).wt x) :
    0 < (p i).wt (x i) := by
  by_contra! h
  have z := le_antisymm h ((p i).pos _)
  have e : (independent p).wt x = 0 := prod_eq_zero (mem_univ i) z
  exact pos.ne' e

theorem refresh (p : ∀ i, Law (Z i)) (i : I) (f : (∀ i, Z i) → ℝ) :
    (independent p).avg f = (independent p).avg (fun x =>
      (p i).avg fun v => f (Function.update x i v)) := by
  let swap := fun a : (∀ i, Z i) × Z i => (Function.update a.1 i a.2,a.1 i)
  have inv : Function.Involutive swap := by intro a; simp [swap]
  let e := inv.toPerm
  let g := fun a : (∀ i, Z i) × Z i => (independent p).wt a.1*(p i).wt a.2*f a.1
  have equal (a : (∀ i, Z i) × Z i) : g (e a) =
      (independent p).wt a.1*(p i).wt a.2*f (Function.update a.1 i a.2) := by
    change g (swap a) = _
    simp only [g,swap,independent]
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    have erase : (∏ j ∈ univ.erase i, (p j).wt (Function.update a.1 i a.2 j)) =
        ∏ j ∈ univ.erase i, (p j).wt (a.1 j) := prod_congr rfl fun j h => by
      rw [Function.update_of_ne (mem_erase.mp h).1]
    rw [erase,← mul_prod_erase _ (fun j => (p j).wt (a.1 j)) (mem_univ i)]; ring
  have eq := Equiv.sum_comp e g
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  simp only [equal] at eq
  have z (x : ∀ i, Z i) : ∑ v, g (x,v) = (independent p).wt x*f x := by
    simp only [g,← sum_mul,← mul_sum,Law.total,mul_one]
  simp only [z,mul_assoc] at eq
  unfold Law.avg; simp only [mul_sum]; exact eq.symm

theorem marginal (p : ∀ i, Law (Z i)) (i : I) (f : Z i → ℝ) :
    (independent p).avg (fun x => f (x i)) = (p i).avg f := by
  rw [refresh p i]; simp only [Function.update_self,Law.const]

omit [DecidableEq I] in
theorem support_mono (p : Law I) {f g : I → ℝ} (h : ∀ i, 0 < p.wt i → f i ≤ g i) :
    p.avg f ≤ p.avg g := by
  refine sum_le_sum fun i _ => ?_
  rcases (p.pos i).eq_or_lt with e|e
  · simp [← e]
  · exact mul_le_mul_of_nonneg_left (h i e) e.le
end Laws

variable [Fintype X] [Fintype Y] [Fintype K] [Nonempty K] {P : Protocol X Y K R s t}

instance : Fintype (Stage P) := Fintype.ofInjective (fun a => (a.base,a.fixed)) (by
  rintro ⟨_,_⟩ ⟨_,_⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl⟩ := e; rfl)

abbrev Coin (P : Protocol X Y K R s t) := (A : Stage P) → A.V
abbrev Tape (P : Protocol X Y K R s t) (T : ℕ) := Fin T → Coin P
abbrev Play (P : Protocol X Y K R s t) (T : ℕ) := Tape P T × Coin P

structure Setup (P : Protocol X Y K R s t) [Fintype X] [Fintype Y] [Fintype K] [Nonempty K]
    (T : ℕ) (δ : ℝ) where
  start : Table X Y
  pos : 0 < δ
  room : ((t:ℝ)*δ+6*T*U s t) < (Fintype.card X:ℝ)*δ
  tiny : (U s t:ℝ)*δ ≤ 0.000001
  size : (T:ℝ)*U s t*δ ≤ 0.000001
  many : (pool s:ℝ)*U s t*δ ≤ 0.000001

namespace Setup
variable (d : Setup P T δ)

def Ready (A : Stage P) := (A.fixed.card:ℝ)*δ + t*δ + 3*U s t < (Fintype.card X:ℝ)*δ

include d in
theorem laws (A : Stage P) : ∃ p q : Law A.V, Equilibrium p A.D δ A.score ∧
    Capped q A.D (100*δ) ∧ (Ready (δ := δ) A → ∀ v, 0 < q.wt v →
      Elite p A.score (Strong p A.score A.Bad) v) := by
  obtain ⟨p,opt⟩ := optimal A.D δ d.pos.le A.initial A.D_empty A.score A.pair
  by_cases r : Ready (δ := δ) A
  · have a := (A.weight p δ).1
    have room : A.fixed.card + t + (A.heavy p δ).card < Fintype.card X := by
      unfold Ready at r
      have h : ((A.fixed.card + t + (A.heavy p δ).card:ℕ):ℝ)*δ < (Fintype.card X:ℝ)*δ := by
        push_cast; linarith
      exact_mod_cast (lt_of_mul_lt_mul_right h d.pos.le)
    obtain ⟨q,cap,e⟩ := A.select opt d.pos.le d.tiny room
    exact ⟨p,q,opt,cap,fun _ => e⟩
  · exact ⟨p,p,opt,fun x => (opt.1 x).trans (by linarith [d.pos]),fun a => False.elim (r a)⟩

def voters (A : Stage P) := (d.laws A).choose
def draws (A : Stage P) := (d.laws A).choose_spec.choose

theorem opt (A : Stage P) : Equilibrium (d.voters A) A.D δ A.score :=
  (d.laws A).choose_spec.choose_spec.1

theorem cap (A : Stage P) : Capped (d.draws A) A.D (100*δ) :=
  (d.laws A).choose_spec.choose_spec.2.1

def step (A : Stage P) (c : Coin P) : Stage P where
  base := A.patch (c A) A.base
  fixed := A.fixed ∪ A.heavy (d.voters A) δ ∪ A.localHeavy (d.voters A) δ (c A)

def state (a : Tape P T) : ℕ → Stage P
  | 0 => ⟨d.start,∅⟩
  | i+1 => if h : i < T then d.step (state a i) (a ⟨i,h⟩) else state a i

def move (a : Tape P T) (i : ℕ) : (d.state a i).V :=
  if h : i < T then a ⟨i,h⟩ (d.state a i) else (d.state a i).initial

def change (a : Tape P T) (i : ℕ) := (d.state a i).D (d.move a i)

theorem base_step (a : Tape P T) (i : ℕ) : (d.state a (i+1)).base =
    (d.state a i).patch (d.move a i) (d.state a i).base := by
  rw [state,move]; split
  · rfl
  · funext x; simp [Stage.patch,Stage.D_empty]

theorem fixed_step (a : Tape P T) {i : ℕ} (hi : i < T) : (d.state a (i+1)).fixed =
    let A := d.state a i
    A.fixed ∪ A.heavy (d.voters A) δ ∪ A.localHeavy (d.voters A) δ (d.move a i) := by
  rw [state,move,dite_eq_left hi,dite_eq_left hi]; rfl

theorem mono (a : Tape P T) : Monotone (fun i => (d.state a i).fixed) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < T
  · rw [d.fixed_step a hi]; exact subset_union_left.trans subset_union_left
  · rw [state,dite_eq_right hi]

theorem bound (a : Tape P T) (i : ℕ) (hi : i ≤ T) :
    ((d.state a i).fixed.card:ℝ)*δ ≤ 6*i*U s t := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    have c := ih (by omega)
    rw [d.fixed_step a hi]
    let A := d.state a i
    obtain ⟨l,r⟩ := A.weight (d.voters A) δ
    have z := (card_union_le (A.fixed ∪ A.heavy (d.voters A) δ)
      (A.localHeavy (d.voters A) δ (d.move a i))).trans (Nat.add_le_add (card_union_le ..) le_rfl)
    have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr z) d.pos.le
    push_cast at h ⊢
    dsimp only [A] at h l r ⊢
    linarith [r (d.move a i)]

theorem ready (a : Tape P T) {i : ℕ} (hi : i < T) : Ready (δ := δ) (d.state a i) := by
  have h : (i:ℝ)+1 ≤ T := by exact_mod_cast hi
  unfold Ready
  linarith [d.bound a i hi.le,d.room,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (U s t))]

theorem lock (a : Tape P T) {i : ℕ} (hi : i < T) : d.change a i ⊆ (d.state a (i+1)).fixed := by
  intro x hx
  let A := d.state a i
  have xq : x ∈ A.Q (d.move a i) := A.sub _ hx
  have z : δ ≤ 1 := by
    have h : (1:ℝ) ≤ U s t := by exact_mod_cast (show 1 ≤ U s t by unfold U; omega)
    nlinarith [d.tiny,d.pos]
  rw [d.fixed_step a hi]
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z.trans ?_⟩)
  exact ((d.voters A).const 1).symm.le.trans ((d.voters A).mono fun r =>
    (yes (show x ∈ A.W (d.move a i) r from mem_union_left _ (mem_union_left _ xq))).symm.le)

theorem disjoint (a : Tape P T) (i j : ℕ) (x : X) (l : x ∈ d.change a i) (r : x ∈ d.change a j) : i=j := by
  have nonempty (k : ℕ) (h : x ∈ d.change a k) : k<T := by
    by_contra ne; simp [change,move,ne,Stage.D_empty] at h
  rcases lt_trichotomy i j with e|e|e
  · exact False.elim ((d.state a j).free _ r ((d.mono a e) (d.lock a (nonempty i l) l)))
  · exact e
  · exact False.elim ((d.state a i).free _ l ((d.mono a e) (d.lock a (nonempty j r) r)))

def final (a : Tape P T) := (d.state a T).base

theorem unchanged (a : Tape P T) (i j : ℕ) (le : i ≤ j) (x : X)
    (avoid : ∀ k, i ≤ k → k < j → x ∉ d.change a k) : (d.state a j).base x = (d.state a i).base x := by
  induction j, le using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    rw [d.base_step]
    exact (ite_eq_right (avoid j h (by omega))).trans (ih fun k u v => avoid k u (by omega))

theorem frozen (a : Tape P T) {i : ℕ} (hi : i ≤ T) : (d.state a i).Extends (d.final a) := by
  intro x hx
  exact d.unchanged a i T hi x (fun j h _ e => (d.state a j).free _ e (d.mono a h hx))

def choices := independent (fun _ : Fin T => independent d.draws)
def samples := independent d.voters
def law := tensor d.choices d.samples

def prior (i : ℕ) (w : Play P T) : Play P T :=
  (fun j => if j.val < i then w.1 j else fun A => A.initial,w.2)

theorem same {i : ℕ} {a b : Tape P T} (eq : ∀ j : Fin T, j.val < i → a j = b j) :
    d.state a i = d.state b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,state,ih (fun j h => eq j (by omega))]
    split
    · rename_i hi; rw [eq ⟨i,hi⟩ (by simp)]
    · rfl

omit [Fintype X] [Fintype Y] in
theorem prior_agree {i : ℕ} {w u : Play P T} (e : prior i w = prior i u) (j : Fin T) (lt : j.val < i) :
    w.1 j = u.1 j := by simpa only [prior,ite_eq_left lt] using congrFun (congrArg Prod.fst e) j

theorem process_marginal {i : ℕ} (hi : i < T) (h : Play P T) (x : X) :
    mass d.law.wt (fun w => x ∈ d.change w.1 i ∧ prior i w = h) ≤
      (100*δ)*mass d.law.wt (fun w => prior i w = h) := by
  rw [← prob_mass,← prob_mass,prob,prob,law,tensor_avg,tensor_avg,← Law.scale,choices,
    refresh (fun _ : Fin T => independent d.draws) ⟨i,hi⟩]
  apply Law.mono
  intro a
  rw [Law.swap]
  rw [← Law.scale]
  apply Law.mono
  intro b
  let j : Fin T := ⟨i,hi⟩
  let A := d.state a i
  have eq (v : Coin P) : prior i (Function.update a j v,b) = prior i (a,b) := by
    unfold prior; congr 1; funext k
    split
    · rename_i hk
      exact Function.update_of_ne (show k ≠ j from fun e => (by subst k; exact lt_irrefl _ hk)) _ _
    · rfl
  have c (v : Coin P) : d.change (Function.update a j v) i = A.D (v A) := by
    have z : d.state (Function.update a j v) i = A := d.same fun k hk =>
      Function.update_of_ne (show k ≠ j from fun e => (by subst k; exact lt_irrefl _ hk)) _ _
    unfold change move
    rw [dite_eq_left hi,Function.update_self,z]
  simp only [show (⟨i,hi⟩ : Fin T) = j from rfl,c,eq]
  by_cases h₀ : prior i (a,b) = h
  · simp only [h₀,and_true,yes,mul_one]
    exact (marginal d.draws A (fun v => probe (x ∈ A.D v))).le.trans (d.cap A x)
  · simp [h₀,Law.const]

def process : Process (Play P T) (Play P T) X T (100*δ) where
  weight := d.law.wt
  nonneg := d.law.pos
  total := by simpa [mass] using d.law.total
  past := prior
  patch i w := d.change w.1 i
  readable i j lt hj w u eq := by
    have hi := lt.trans hj
    have same := prior_agree eq
    constructor
    · apply Prod.ext
      · funext k; simp only [prior]; split
        · rename_i hk; exact same k (hk.trans lt)
        · rfl
      · have e := congrArg Prod.snd eq
        exact e
    · unfold change move
      rw [dite_eq_left hi,dite_eq_left hi,same ⟨i,hi⟩ lt,d.same (i := i) (fun k hk => same k (hk.trans lt))]
  marginal _ hi := d.process_marginal hi

def test (w : Play P T) (i : ℕ) := (d.state w.1 i).survey (d.final w.1) (w.2 (d.state w.1 i))

def table (w : Play P T) (i : ℕ) :=
  (d.state w.1 i).patch (w.2 (d.state w.1 i)) (d.final w.1)

def found (w : Play P T) (b : ℕ) :=
  (range T).filter fun j => ∃ i ≤ j, Touch ((d.test w i).seen (d.table w i) b) (d.change w.1 j)

def count (b : ℕ) (w : Play P T) := (d.found w b).card

def future (a : Tape P T) (i : ℕ) := ((range T).filter (fun j => i < j)).biUnion (d.change a)

theorem size_future (a : Tape P T) (i : ℕ) : (d.future a i).card ≤ T*U s t := by
  apply (card_biUnion_le ..).trans
  apply (sum_le_sum (g := fun _ => U s t) fun j _ => (d.state a j).D_size _).trans
  rw [sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  exact (card_filter_le ..).trans_eq (card_range _)

theorem free_future (a : Tape P T) (i : ℕ) : ¬ Touch (d.future a i) (d.state a (i+1)).fixed := by
  rintro ⟨x,h,u⟩
  obtain ⟨j,b,c⟩ := mem_biUnion.mp h
  exact (d.state a j).free _ c (d.mono a (mem_filter.mp b).2 u)

theorem upgrade (a : Tape P T) (ha : 0 < d.choices.wt a) (i : ℕ) (hi : i<T)
    (miss : ¬ Touch (P.privateRows (d.final a) (P.winner (d.final a))) (d.change a i)) :
    0.004 ≤ prob d.samples (fun b => i ∈ d.found (a,b) R) := by
  let A := d.state a i
  let L := d.future a i
  let F := d.final a
  let v := d.move a i
  have late : A.Later v F L := by
    refine ⟨d.frozen a hi.le,fun x h => ?_,miss⟩
    have e := d.unchanged a (i+1) T hi x (fun j hj hT m =>
      h (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hT,hj⟩,m⟩))
    rw [d.base_step] at e
    exact e
  have valid : 0 < (d.draws A).wt v := by
    unfold v move
    rw [dite_eq_left hi]
    exact factor d.draws _ A (factor (fun _ : Fin T => independent d.draws) a ⟨i,hi⟩ ha)
  have elite := (d.laws A).choose_spec.choose_spec.2.2 (d.ready a hi) v valid
  have q : (L.card:ℝ)*δ ≤ 0.000001 := by
    have c : (L.card:ℝ) ≤ (T:ℝ)*U s t := by exact_mod_cast d.size_future a i
    exact (mul_le_mul_of_nonneg_right c d.pos.le).trans d.size
  have no := d.free_future a i
  rw [d.fixed_step a hi] at no
  have heavy : ¬ Touch L (A.heavy (d.voters A) δ) := by
    rintro ⟨x,h,u⟩; exact no ⟨x,h,mem_union_left _ (mem_union_right _ u)⟩
  have loc : ¬ Touch L (A.localHeavy (d.voters A) δ v) := by
    rintro ⟨x,h,u⟩; exact no ⟨x,h,mem_union_right _ u⟩
  have pooling := A.pooling (d.opt A) d.pos.le d.tiny d.many q loc heavy elite late
  let hit := fun r => Touch ((A.survey F r).seen (A.patch r F) R) (A.D v)
  apply le_trans (b := prob d.samples fun b => hit (b A))
  · rw [prob,samples,marginal d.voters A (fun r => probe (hit r))]
    exact pooling.trans (prob_mono _ fun _ h => h.1)
  apply prob_mono
  exact fun b h => mem_filter.mpr ⟨mem_range.mpr hi,i,le_rfl,h⟩

theorem discovery_lower : 0.004*((T:ℝ)-t) ≤ d.law.avg (fun w => d.count R w) := by
  rw [law,tensor_avg]
  refine (d.choices.const _).symm.le.trans (support_mono _ fun a ha => ?_)
  let S := (range T).filter fun j => ¬ Touch
    (P.privateRows (d.final a) (P.winner (d.final a))) (d.change a j)
  have c : T ≤ S.card+t := by
    let path := fun _ : Unit => P.privateRows (d.final a) (P.winner (d.final a))
    let bad := fun j => Touch (path ()) (d.change a j)
    have l : ((range T).filter bad).card ≤ (path ()).card := by
      let B := (range T).filter bad
      have existsRow (i : B) : ∃ x : path (), x.val ∈ d.change a i.val := by
        obtain ⟨x,h,u⟩ := (mem_filter.mp i.property).2
        exact ⟨⟨x,h⟩,u⟩
      choose row hr using existsRow
      have inj : Function.Injective row := fun i j e => Subtype.ext
        (d.disjoint a i.val j.val _ (e ▸ hr i) (hr j))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective row inj
    have u : ((range T).filter bad).card + S.card = T := by
      exact (card_filter_add_card_filter_not bad).trans (card_range _)
    have z := l.trans (P.small _)
    omega
  have le : (T:ℝ) ≤ S.card+(t:ℝ) := by exact_mod_cast c
  have z : (∑ _i ∈ S, (0.004:ℝ)) ≤ ∑ i ∈ S, prob d.samples (fun b => i ∈ d.found (a,b) R) :=
    sum_le_sum fun i hi => d.upgrade a ha i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  simp only [sum_const,nsmul_eq_mul,prob] at z
  rw [← avg_sum d.samples S (fun i b => probe (i ∈ d.found (a,b) R))] at z
  apply le_trans (by linarith : 0.004*((T:ℝ)-t) ≤ S.card*(0.004:ℝ))
  refine z.trans (d.samples.mono fun b => ?_)
  let F := d.found (a,b) R
  have h : S.filter (fun i => i ∈ F) ⊆ F := fun _ e => (mem_filter.mp e).2
  rw [show (∑ i ∈ S, probe (i ∈ d.found (a,b) R)) = ∑ _i ∈ S.filter (fun i => i ∈ F), (1:ℝ) by
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl; intro i _
    change probe (i ∈ F) = if i ∈ F then 1 else 0
    by_cases e : i ∈ F <;> simp [e]]
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card h)

#print axioms discovery_lower
#print axioms process_marginal
#print axioms disjoint
end Setup
end JointProbes
