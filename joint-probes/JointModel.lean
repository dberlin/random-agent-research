module
public import Voters
public import SeparateProbes

/-! The comparison model has one private tree per key and an adaptive
batch program per pair of transcripts. Its rank specification is required
only for actual runs. The program may always be truncated off its domain. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset
open scoped Classical
variable {X Y K : Type} {R s t : ℕ}

abbrev Table (X Y : Type) := X → Y
abbrev History (X Y : Type) := List (X → Option Y)

structure Program (X Y : Type) where
  next : History X Y → Finset X
  output : History X Y → Bool

namespace Program
variable (P : Program X Y)

def mask (a : Finset X) (B : Table X Y) : X → Option Y := fun i => if i ∈ a then some (B i) else none

def hist (B : Table X Y) : ℕ → History X Y
  | 0 => []
  | i+1 => let h := hist B i; mask (P.next h) B :: h

def seen (B : Table X Y) : ℕ → Finset X
  | 0 => ∅
  | i+1 => seen B i ∪ P.next (P.hist B i)

theorem mono (B : Table X Y) : Monotone (P.seen B) :=
  monotone_nat_of_le_succ fun i => by rw [seen]; exact subset_union_left

theorem replay (B F : Table X Y) (i : ℕ) (agree : ∀ x ∈ P.seen B i, B x = F x) :
    P.hist B i = P.hist F i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [seen] at agree
    have e := ih fun x h => agree x (mem_union_left _ h)
    rw [hist,hist,← e]
    congr 1; funext x
    by_cases hx : x ∈ P.next (P.hist B i)
    · simp [mask,hx,agree x (mem_union_right _ hx)]
    · simp [mask,hx]
end Program

structure Protocol (X Y K : Type) (R s t : ℕ) where
  tree : K → Tree X Y
  decode : K → Transcript X Y → Y
  compare : K → K → Transcript X Y → Transcript X Y → Program X Y
  bounded : ∀ i j u v B, ((compare i j u v).seen B R).card ≤ s
  rank : Table X Y → K → ℕ
  strict : ∀ B, Function.Injective (rank B)
  correct : ∀ B i j, let p := compare i j ((tree i).run B) ((tree j).run B);
    p.output (p.hist B R) = true ↔ rank B i < rank B j
  limited : ∀ B i, (∀ j, rank B i ≤ rank B j) → ((tree i).run B).length ≤ t
  avoids : ∀ B i, (∀ j, rank B i ≤ rank B j) → ∀ x, B x ≠ decode i ((tree i).run B)

/-- Information returned by the first t private queries, even on a losing key. -/
theorem cut_replay (T : Tree X Y) (B F : Table X Y) (t : ℕ)
    (agree : ∀ i ∈ rows ((T.run B).take t), B i = F i) (short : (T.run F).length ≤ t) :
    T.run B = T.run F := by
  induction T generalizing t with
  | stop => rfl
  | ask x next ih =>
    cases t with
    | zero => simp [Tree.run] at short
    | succ n =>
      have a := agree x (by simp [Tree.run,rows])
      simp only [Tree.run,a,List.length_cons,Nat.succ_le_succ_iff] at short ⊢
      rw [ih _ _ _ short]
      intro i hi
      apply agree
      simp only [Tree.run,List.take_succ_cons,rows,List.map_cons,List.toFinset_cons,a]
      exact mem_insert_of_mem hi

theorem rows_size (a : Transcript X Y) : (rows a).card ≤ a.length := by
  exact (List.toFinset_card_le _).trans_eq (List.length_map ..)

def value (a b : ℕ) : ℝ := if a < b then 1 else if a=b then 1/2 else 0

theorem value_sum (a b : ℕ) : value a b + value b a = 1 := by
  rcases lt_trichotomy a b with e|e|e
  · simp [value,e,e.not_gt,Ne.symm e.ne]
  · subst b; norm_num [value]
  · simp [value,e,e.not_gt,Ne.symm e.ne]

theorem value_nn (a b : ℕ) : 0 ≤ value a b := by unfold value; split_ifs <;> norm_num

theorem value_mono {a b : ℕ} (e : a ≤ b) (c : ℕ) : value b c ≤ value a c := by
  unfold value; split_ifs <;> norm_num
  all_goals omega

theorem value_triple (a b c : ℕ) :
    1-probe (b=a ∧ c=a)/4 ≤ value a b*value a c+value b c*value b a+value c a*value c b := by
  rcases lt_trichotomy a b with x|x|x <;> rcases lt_trichotomy a c with y|y|y <;>
    rcases lt_trichotomy b c with z|z|z <;> first | omega | subst_vars
  all_goals unfold value probe; split_ifs <;> first | omega | norm_num

namespace Protocol
variable (P : Protocol X Y K R s t)

def privateRows (B : Table X Y) (i : K) := rows ((P.tree i).run B)

def plan (B : Table X Y) (i j : K) := P.compare i j ((P.tree i).run B) ((P.tree j).run B)

def joint (B : Table X Y) (i j : K) := (P.plan B i j).seen B R

def footprint (B : Table X Y) (i j : K) := (P.privateRows B i ∪ P.privateRows B j) ∪ P.joint B i j

def payoff (B : Table X Y) (i j : K) := value (P.rank B i) (P.rank B j)

theorem joint_bound (B : Table X Y) (i j : K) : (P.joint B i j).card ≤ s := P.bounded ..

theorem private_replay {B F : Table X Y} {i : K}
    (a : ∀ x ∈ P.privateRows B i, B x = F x) : (P.tree i).run B = (P.tree i).run F :=
  Tree.replay _ _ _ fun x h _ => a x h

theorem stable {B F : Table X Y} {i j : K} (a : ∀ x ∈ P.footprint B i j, B x = F x) :
    P.payoff B i j = P.payoff F i j := by
  have e := P.private_replay (B := B) (F := F) (i := i) fun x h => a x (mem_union_left _ (mem_union_left _ h))
  have d := P.private_replay (B := B) (F := F) (i := j) fun x h => a x (mem_union_left _ (mem_union_right _ h))
  have r := (P.plan B i j).replay B F R (fun x h => a x (mem_union_right _ h))
  have same : P.rank B i < P.rank B j ↔ P.rank F i < P.rank F j := by
    refine (P.correct B i j).symm.trans (Iff.trans ?_ (P.correct F i j))
    unfold plan at r; rw [r,e,d]
  simp only [payoff,value,same,(P.strict B).eq_iff,(P.strict F).eq_iff]

variable [Fintype K] [Nonempty K]

def winner (B : Table X Y) := (Finite.exists_min (P.rank B)).choose

theorem wins (B : Table X Y) : ∀ j, P.rank B (P.winner B) ≤ P.rank B j :=
  (Finite.exists_min (P.rank B)).choose_spec

theorem win_lt (B : Table X Y) {j : K} (ne : P.winner B ≠ j) : P.rank B (P.winner B) < P.rank B j :=
  (P.wins B j).lt_of_ne ((P.strict B).ne ne)

theorem short (B : Table X Y) : ((P.tree (P.winner B)).run B).length ≤ t := P.limited B _ (P.wins B)

theorem small (B : Table X Y) : (P.privateRows B (P.winner B)).card ≤ t := (rows_size _).trans (P.short B)

end Protocol

def pool (s : ℕ) := 32*(s+1)
def U (s t : ℕ) := t + pool s*s + s + 1

structure Stage (P : Protocol X Y K R s t) where
  base : Table X Y
  fixed : Finset X

namespace Stage
variable [Fintype K] [Nonempty K] {P : Protocol X Y K R s t} (A : Stage P)

def Extends (B : Table X Y) := ∀ x ∈ A.fixed, B x = A.base x

/-- One table qualifies the private transcript, not necessarily the extra
assignments. We reserve a single additional cell also when s is zero. -/
def V := {z : Table X Y × Table X Y × Finset X //
  A.Extends z.1 ∧ A.Extends z.2.1 ∧ z.2.2.card ≤ pool s*s+1 ∧
    (P.tree (P.winner z.1)).run z.1 = (P.tree (P.winner z.1)).run z.2.1}

instance [Fintype X] [Fintype Y] : Fintype A.V := by unfold V; infer_instance

def key (v : A.V) := P.winner v.val.1
def tab (v : A.V) := v.val.2.1
def Q (v : A.V) := P.privateRows (A.tab v) (A.key v) ∪ v.val.2.2
def D (v : A.V) := (A.Q v).filter (fun x => A.tab v x ≠ A.base x)

def patch (v : A.V) (B : Table X Y) : Table X Y := fun x => if x ∈ A.D v then A.tab v x else B x

def basic (B : Table X Y) (e : A.Extends B) (l : Finset X) (size : l.card ≤ pool s*s+1) : A.V :=
  ⟨(B,B,l),e,e,size,rfl⟩

def initial := A.basic A.base (fun _ _ => rfl) ∅ (by simp)

theorem D_empty : A.D A.initial = ∅ := by
  exact eq_empty_of_forall_notMem fun _ e => (mem_filter.mp e).2 rfl

theorem private_size (v : A.V) : ((P.tree (A.key v)).run (A.tab v)).length ≤ t :=
  v.property.2.2.2 ▸ P.short v.val.1

theorem Q_size (v : A.V) : (A.Q v).card ≤ U s t := by
  apply (card_union_le ..).trans
  have a := (rows_size _).trans (A.private_size v)
  have b := v.property.2.2.1
  unfold U Protocol.privateRows
  omega

theorem sub (v : A.V) : A.D v ⊆ A.Q v := filter_subset ..

theorem free (v : A.V) {x : X} (h : x ∈ A.D v) : x ∉ A.fixed := fun hx =>
  (mem_filter.mp h).2 (v.property.2.1 x hx)

theorem D_size (v : A.V) : (A.D v).card ≤ U s t := (card_le_card (A.sub v)).trans (A.Q_size v)

def Respects (v : A.V) (F : Table X Y) := ∀ x ∈ A.Q v, A.tab v x = F x

theorem realizes {v : A.V} {B : Table X Y} (h : A.Respects v B) :
    (P.tree (A.key v)).run (A.tab v) = (P.tree (A.key v)).run B :=
  P.private_replay fun x hx => h x (mem_union_left _ hx)

theorem own (v : A.V) : A.Respects v (A.patch v A.base) := by
  intro x hx; unfold patch
  split
  · rfl
  · rename_i h; exact by_contra fun ne => h (mem_filter.mpr ⟨hx,ne⟩)

def Bad (v r : A.V) := ∃ x ∈ A.Q v, x ∈ A.Q r ∧ A.tab v x ≠ A.tab r x

theorem swap_bad (v r : A.V) : A.Bad v r ↔ A.Bad r v := by
  constructor <;> rintro ⟨x,h,k,e⟩ <;> exact ⟨x,k,h,Ne.symm e⟩

def pairTable (v r : A.V) := A.patch r (A.patch v A.base)

theorem pair_left {v r : A.V} (ok : ¬ A.Bad v r) : A.Respects v (A.pairTable v r) := by
  intro x hx
  unfold pairTable patch
  split
  · rename_i h; exact by_contra fun e => ok ⟨x,hx,A.sub r h,e⟩
  · exact A.own v x hx

theorem pair_comm {v r : A.V} (ok : ¬ A.Bad v r) : A.pairTable v r = A.pairTable r v := by
  funext x; unfold pairTable patch
  split_ifs with a b c <;> try rfl
  exact by_contra fun e => ok ⟨x,A.sub v b,A.sub r a,Ne.symm e⟩

theorem pair_right {v r : A.V} (ok : ¬ A.Bad v r) : A.Respects r (A.pairTable v r) := by
  rw [A.pair_comm ok]; exact A.pair_left ((A.swap_bad v r).not.mp ok)

def J (v r : A.V) := P.joint (A.pairTable v r) (A.key v) (A.key r)
def W (v r : A.V) := A.Q v ∪ A.Q r ∪ A.J v r

theorem W_size (v r : A.V) : (A.W v r).card ≤ 3*U s t := by
  have j : (A.J v r).card ≤ s := P.joint_bound ..
  have l : s ≤ U s t := by unfold U; omega
  apply (card_union_le ..).trans
  exact (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add (A.Q_size v) (A.Q_size r))) (j.trans l)).trans (by omega)

def score (v r : A.V) : ℝ := if A.Bad v r then 1/2 else P.payoff (A.pairTable v r) (A.key v) (A.key r)

theorem pair (v r : A.V) : A.score v r + A.score r v = 1 := by
  by_cases e : A.Bad v r
  · norm_num [score,e,(A.swap_bad v r).mp e]
  · rw [score,score,ite_eq_right e,ite_eq_right ((A.swap_bad v r).not.mp e),A.pair_comm e]; exact value_sum ..

theorem nn (v r : A.V) : 0 ≤ A.score v r := by
  unfold score; split
  · norm_num
  · exact value_nn ..

theorem agrees {v r : A.V} {B : Table X Y} (vok : A.Respects v B) (rok : A.Respects r B)
    (joint : ∀ x ∈ A.J v r, A.pairTable v r x = B x) :
    A.score v r = P.payoff B (A.key v) (A.key r) := by
  have ok : ¬ A.Bad v r := by
    rintro ⟨x,h,k,e⟩; exact e ((vok x h).trans (rok x k).symm)
  rw [score,ite_eq_right ok]
  apply P.stable
  intro x hx
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp h with h|h
    · unfold Protocol.privateRows at h
      rw [← A.realizes (A.pair_left ok)] at h
      have e : x ∈ A.Q v := mem_union_left _ h
      exact ((A.pair_left ok) x e).symm.trans (vok x e)
    · unfold Protocol.privateRows at h
      rw [← A.realizes (A.pair_right ok)] at h
      have e : x ∈ A.Q r := mem_union_left _ h
      exact ((A.pair_right ok) x e).symm.trans (rok x e)
  · exact joint x h

theorem conflicts {v r : A.V} (bad : A.Bad v r) : Touch (A.Q v) (A.D r) ∨ Touch (A.Q r) (A.D v) := by
  obtain ⟨x,h,k,e⟩ := bad
  by_cases n : A.tab r x = A.base x
  · exact Or.inr ⟨x,k,mem_filter.mpr ⟨h,fun b => e (b.trans n.symm)⟩⟩
  · exact Or.inl ⟨x,h,mem_filter.mpr ⟨k,n⟩⟩

theorem evade {v r z : A.V} (ok : ¬ A.Bad v r) (h : ¬ crash A.D A.W v r z) :
    A.score v r = P.payoff (A.patch z (A.pairTable v r)) (A.key v) (A.key r) := by
  have same (x : X) (hx : x ∈ A.W v r) :
      A.pairTable v r x = A.patch z (A.pairTable v r) x :=
    (ite_eq_right (show x ∉ A.D z from fun a => h ⟨x,hx,a⟩)).symm
  apply A.agrees
  · exact fun x e => (A.pair_left ok x e).trans (same x (mem_union_left _ (mem_union_left _ e)))
  · exact fun x e => (A.pair_right ok x e).trans (same x (mem_union_left _ (mem_union_right _ e)))
  · exact fun x e => same x (mem_union_right _ e)

theorem disjoint_bad {v r z : A.V}
    (h : ¬ crash A.D A.W r z v) (k : ¬ crash A.D A.W z v r) : ¬ A.Bad v r := by
  intro bad
  rcases A.conflicts bad with ⟨x,b,c⟩|⟨x,b,c⟩
  · exact k ⟨x,mem_union_left _ (mem_union_right _ b),c⟩
  · exact h ⟨x,mem_union_left _ (mem_union_left _ b),c⟩

theorem commute {v r : A.V} (ok : ¬ A.Bad v r) (B : Table X Y) :
    A.patch v (A.patch r B) = A.patch r (A.patch v B) := by
  funext x; unfold patch
  split_ifs with a b c <;> try rfl
  exact by_contra fun e => ok ⟨x,A.sub v a,A.sub r b,e⟩

theorem coherent (v r z : A.V) (h : ¬ crash A.D A.W v r z) (k : ¬ crash A.D A.W r z v)
    (l : ¬ crash A.D A.W z v r) :
    1-probe (A.key r = A.key v ∧ A.key z = A.key v)/4 ≤
      A.score v r*A.score v z + A.score r z*A.score r v + A.score z v*A.score z r := by
  have a := A.disjoint_bad k l
  have b := A.disjoint_bad l h
  have c := A.disjoint_bad h k
  let B := A.patch z (A.pairTable v r)
  have vr := A.evade a h
  have rz := A.evade b k
  have zv := A.evade c l
  unfold pairTable at rz zv
  rw [A.commute ((A.swap_bad ..).not.mp c) _,A.commute a] at rz
  rw [A.commute ((A.swap_bad ..).not.mp c) _,A.commute b] at zv
  have flip (i j : A.V) (eq : A.score i j = P.payoff B (A.key i) (A.key j)) :
      A.score j i = P.payoff B (A.key j) (A.key i) := by
    have e := A.pair i j
    rw [eq] at e
    unfold Protocol.payoff at *
    linarith [value_sum (P.rank B (A.key i)) (P.rank B (A.key j))]
  rw [flip v r vr,flip r z rz,flip z v zv,vr,rz,zv]
  have e := value_triple (P.rank B (A.key v)) (P.rank B (A.key r)) (P.rank B (A.key z))
  rw [(P.strict B).eq_iff,(P.strict B).eq_iff] at e
  exact e

variable [Fintype X] [Fintype Y] {δ : ℝ}

def heavy (p : Law A.V) (δ : ℝ) :=
  univ.filter fun x => δ ≤ p.avg (fun i => prob p fun j => x ∈ A.W i j)

def localHeavy (p : Law A.V) (δ : ℝ) (v : A.V) :=
  univ.filter fun x => δ ≤ prob p (fun j => x ∈ A.W v j)

theorem weight (p : Law A.V) (δ : ℝ) :
    (A.heavy p δ).card*δ ≤ (3:ℝ)*U s t ∧ ∀ v, (A.localHeavy p δ v).card*δ ≤ (3:ℝ)*U s t := by
  have term (S : Finset X) (i j : A.V) :
      (∑ x ∈ S, probe (x ∈ A.W i j)) ≤ (3:ℝ)*U s t := by
    have c := (card_le_card (show S.filter (fun x => x ∈ A.W i j) ⊆ A.W i j from
      fun _ h => (mem_filter.mp h).2)).trans (A.W_size i j)
    rw [show (∑ x ∈ S, probe (x ∈ A.W i j)) = ∑ _x ∈ S.filter (fun x => x ∈ A.W i j), (1:ℝ) by
      rw [sum_filter]; exact sum_congr rfl fun x _ => by by_cases h : x ∈ A.W i j <;> simp [h]]
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast c
  have single (S : Finset X) (v : A.V) :
      (∑ x ∈ S, prob p (fun j => x ∈ A.W v j)) ≤ (3:ℝ)*U s t := by
    unfold prob
    rw [← avg_sum p S (fun x j => probe (x ∈ A.W v j))]
    exact (p.mono (term S v)).trans_eq (p.const _)
  constructor
  · let S := A.heavy p δ
    have a := sum_le_sum (s := S) (f := fun _ => δ)
      (g := fun x => p.avg fun i => prob p fun j => x ∈ A.W i j) fun x hx => (mem_filter.mp hx).2
    rw [sum_const,nsmul_eq_mul,← avg_sum p S (fun x i => prob p fun j => x ∈ A.W i j)] at a
    exact a.trans ((p.mono (single S)).trans_eq (p.const _))
  intro v
  have a := sum_le_sum (s := A.localHeavy p δ v) (f := fun _ => δ)
      (g := fun x => prob p fun j => x ∈ A.W v j) fun x hx => (mem_filter.mp hx).2
  rw [sum_const,nsmul_eq_mul] at a
  exact a.trans (single _ _)

theorem light {p : Law A.V} {x : X} (hx : x ∉ A.heavy p δ) :
    prob p (fun v => x ∈ A.Q v) < δ := by
  have b := lt_of_not_ge fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine lt_of_le_of_lt (p.mono fun v => ?_) b
  exact (p.const _).symm.le.trans (p.mono (fun j =>
    probe_mono (fun h => mem_union_left _ (mem_union_left _ h))))

theorem limit {p : Law A.V} (opt : Equilibrium p A.D δ A.score) (v : A.V)
    (ok : ¬ Touch (A.D v) (A.heavy p δ)) : p.avg (A.score v) ≤ 1/2 := by
  apply pure opt A.pair
  intro x hx
  exact lt_of_le_of_lt (prob_mono p fun r h => A.sub r h) (A.light fun e => ok ⟨x,hx,e⟩)

theorem conflict_mass {p : Law A.V} (cap : Capped p A.D δ) (pos : 0 ≤ δ) :
    p.avg (fun v => prob p (A.Bad v)) ≤ 2*(U s t:ℝ)*δ := by
  let e := fun v r => probe (Touch (A.Q v) (A.D r))
  have b : p.avg (fun v => p.avg (e v)) ≤ U s t*δ := by
    refine (p.mono (g := fun _ => U s t*δ) fun v => ?_).trans_eq (p.const _)
    exact (touch_le p _ _ (fun x _ => cap x)).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (A.Q_size v)) pos)
  have a (v r : A.V) : probe (A.Bad v r) ≤ e v r + e r v := by
    unfold e
    by_cases h : A.Bad v r
    · rw [yes h]
      rcases A.conflicts h with h|h
      · rw [yes h]; exact le_add_of_nonneg_right (probe_nn _)
      · rw [yes h]; exact le_add_of_nonneg_left (probe_nn _)
    · rw [no h]; exact add_nonneg (probe_nn _) (probe_nn _)
  have z := p.mono fun v => p.mono (a v)
  simp only [Law.add] at z
  rw [← p.swap p e] at z
  unfold prob
  linarith

omit [Fintype Y] in
/-- A pure challenger for any candidate key. For the baseline winner,
plant its decoded answer at a light, free address off its private path. -/
theorem challenger (ban : Finset X) (room : A.fixed.card + t + ban.card < Fintype.card X)
    (j : K) : ∃ v, ¬ Touch (A.D v) ban ∧ (A.D v).card ≤ 1 ∧
      P.rank (A.patch v A.base) (A.key v) < P.rank (A.patch v A.base) j := by
  by_cases h : P.winner A.base = j
  · subst j
    let i := P.winner A.base
    let S := A.fixed ∪ P.privateRows A.base i ∪ ban
    have c : S.card < Fintype.card X := lt_of_le_of_lt ((card_union_le ..).trans
      (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add le_rfl (P.small _))) le_rfl)) room
    obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by rw [card_univ]; exact c)
    have a : x ∉ A.fixed := fun e => hx.2 (mem_union_left _ (mem_union_left _ e))
    have b : x ∉ P.privateRows A.base i := fun e => hx.2 (mem_union_left _ (mem_union_right _ e))
    have u : x ∉ ban := fun e => hx.2 (mem_union_right _ e)
    let F := fun y => if y=x then P.decode i ((P.tree i).run A.base) else A.base y
    have ext : A.Extends F := fun y hy => ite_eq_right (show y ≠ x from fun e => a (e ▸ hy))
    let v := A.basic F ext {x} (by simp)
    have patch_eq : A.patch v A.base = F := by
      funext y; unfold patch
      split
      · rfl
      · rename_i nh
        by_cases eq : y=x
        · subst y
          exact (show F x = A.base x from by_contra fun ne =>
            nh (mem_filter.mpr ⟨mem_union_right _ (mem_singleton_self _),ne⟩)).symm
        · simp [F,eq]
    have one : A.D v ⊆ {x} := by
      intro y hy
      apply mem_singleton.mpr
      exact by_contra fun ne => (mem_filter.mp hy).2 (show F y = A.base y by simp [F,ne])
    refine ⟨v,?_,(card_le_card one).trans_eq (card_singleton _),?_⟩
    · rintro ⟨y,l,r⟩
      exact u ((mem_singleton.mp (one l)) ▸ r)
    · rw [patch_eq]
      apply P.win_lt
      intro e
      have reading : (P.tree i).run A.base = (P.tree i).run F :=
        P.private_replay fun y hy => (ite_eq_right (show y ≠ x from fun eq => b (eq ▸ hy))).symm
      have no := P.avoids F i (by rw [show i = P.winner F from e.symm]; exact P.wins F) x
      rw [← reading] at no
      exact no (by simp [F])
  · refine ⟨A.initial,by simp [Touch,A.D_empty],by simp [A.D_empty],?_⟩
    have eq : A.patch A.initial A.base = A.base := by funext x; simp [patch,A.D_empty]
    rw [eq]; exact P.win_lt A.base h

def checkSet (v : A.V) (j : K) :=
  let B := A.patch v A.base
  A.Q v ∪ rows (((P.tree j).run B).take t) ∪ P.joint B (A.key v) j

omit [Fintype X] [Fintype Y] in
theorem defeats {v r : A.V} {j : K}
    (better : P.rank (A.patch v A.base) (A.key v) < P.rank (A.patch v A.base) j)
    (key : A.key r = j) (e : ¬ Touch (A.checkSet v j) (A.D r))
    (d : ¬ Touch (A.D v) (A.Q r)) : A.score v r = 1 := by
  subst j
  have ok : ¬ A.Bad v r := by
    intro b
    rcases A.conflicts b with ⟨x,a,b⟩|h
    · exact e ⟨x,mem_union_left _ (mem_union_left _ a),b⟩
    · exact d (touch_comm.mp h)
  let B := A.patch v A.base
  let F := A.pairTable v r
  have same : ∀ x ∈ A.checkSet v (A.key r), B x = F x :=
    fun x hx => (ite_eq_right (show x ∉ A.D r from fun a => e ⟨x,hx,a⟩)).symm
  have short : ((P.tree (A.key r)).run F).length ≤ t := by
    rw [← A.realizes (A.pair_right ok)]; exact A.private_size r
  have replay := cut_replay (P.tree (A.key r)) B F t
    (fun x hx => same x (mem_union_left _ (mem_union_right _ hx))) short
  have cut : ((P.tree (A.key r)).run B).take t = (P.tree (A.key r)).run B := by
    rw [replay]; exact List.take_of_length_le short
  rw [score,ite_eq_right ok]
  have eq : P.payoff B (A.key v) (A.key r) = P.payoff F (A.key v) (A.key r) := by
    apply P.stable
    intro x hx
    apply same
    rcases mem_union.mp hx with h|h
    · apply mem_union_left
      rcases mem_union.mp h with h|h
      · unfold Protocol.privateRows at h
        rw [← A.realizes (A.own v)] at h
        exact mem_union_left _ (mem_union_left _ h)
      · exact mem_union_right _ (by rw [cut]; exact h)
    · exact mem_union_right _ h
  exact eq.symm.trans (ite_eq_left better)

theorem light_atom {p : Law A.V} (marg : Capped p A.D δ) (pos : 0 ≤ δ)
    (tiny : (U s t:ℝ)*δ ≤ 0.000001)
    (ban : Finset X) (heavy : A.heavy p δ ⊆ ban)
    (limit : ∀ v, ¬ Touch (A.D v) ban → (A.D v).card ≤ 1 → p.avg (A.score v) ≤ 1/2)
    (room : A.fixed.card + t + ban.card < Fintype.card X) (j : K) :
    prob p (fun r => A.key r = j) ≤ 0.51 := by
  obtain ⟨v,free,one,better⟩ := A.challenger ban room j
  have light : ¬ Touch (A.D v) (A.heavy p δ) := by
    rintro ⟨x,h,k⟩; exact free ⟨x,h,heavy k⟩
  have cap := limit v free one
  let Z := A.checkSet v j
  have z : Z.card ≤ 2*U s t := by
    have take := rows_size (((P.tree j).run (A.patch v A.base)).take t)
    rw [List.length_take] at take
    have b := (card_union_le (A.Q v) _).trans (Nat.add_le_add (A.Q_size v) take)
    apply (card_union_le ..).trans
    apply (Nat.add_le_add b (P.joint_bound ..)).trans
    unfold U; omega
  have a := touch_le p Z A.D (δ := δ) (fun x _ => marg x)
  have b := touch_le p (A.D v) A.Q (δ := δ) (fun x h => (A.light fun u => light ⟨x,h,u⟩).le)
  have e (r : A.V) : probe (A.key r = j) ≤ A.score v r +
      probe (Touch Z (A.D r)) + probe (Touch (A.D v) (A.Q r)) := by
    have u := A.nn v r
    have w := probe_nn (Touch Z (A.D r))
    have y := probe_nn (Touch (A.D v) (A.Q r))
    by_cases k : A.key r = j
    · rw [yes k]
      by_cases g : Touch Z (A.D r)
      · rw [yes g]; linarith
      by_cases f : Touch (A.D v) (A.Q r)
      · rw [yes f]; linarith
      rw [A.defeats better k g f]; linarith
    · rw [no k]; linarith
  have r := p.mono e
  simp only [Law.add] at r
  have zz : (Z.card:ℝ) ≤ 2*U s t := by exact_mod_cast z
  have yy : ((A.D v).card:ℝ) ≤ U s t := Nat.cast_le.mpr (A.D_size v)
  unfold prob at a b ⊢
  linarith [mul_le_mul_of_nonneg_right zz pos,mul_le_mul_of_nonneg_right yy pos]

theorem select {p : Law A.V} (opt : Equilibrium p A.D δ A.score) (pos : 0 ≤ δ)
    (tiny : (U s t:ℝ)*δ ≤ 0.000001)
    (room : A.fixed.card + t + (A.heavy p δ).card < Fintype.card X) :
    ∃ q : Law A.V, Capped q A.D (100*δ) ∧ ∀ v, 0 < q.wt v →
      Elite p A.score (Strong p A.score A.Bad) v := by
  have moment := second_moment p A.score A.key A.D A.W opt.1 pos tiny A.W_size A.nn
    (A.light_atom opt.1 pos tiny _ (Subset.refl _) (fun v h _ => A.limit opt v h) room) A.coherent
  have conf := A.conflict_mass opt.1 pos
  have good := many_strong p A.score A.Bad A.pair A.nn moment (by linarith)
  have many := many_elite p A.score _ A.pair A.nn good
  exact ⟨_,elite_cap p A.D opt.1 pos _ many,given_support p _ _⟩

#print axioms select
end Stage
#print axioms cut_replay
#print axioms Protocol.stable
#print axioms Stage.agrees
end JointProbes
