module
public import Programs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr

@[expose] public section
namespace DivisorProfiles
open GrowingBudget Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {I X : Type}

/-- In a family of restrictions the free digits have the same meaning in
all rows, and the other digits are fixed within each row. -/
structure Rows (S : Finset (Fin m)) (r : I → X → Input m) : Prop where
  inside : ∀ i ∈ S, ∀ a b x, r a x i = r b x i
  outside : ∀ i ∉ S, ∀ a x y, r a x i = r a y i

def restrictions [Fintype X] (C : Finset I) (r : I → X → Input m) (f : Input m → Bool) :=
  C.image fun a x => f (r a x)

inductive Formula (m : ℕ) where
  | leaf (i : Fin m)
  | const (b : Bool)
  | gate (g : Bool → Bool → Bool) (l r : Formula m)

namespace Formula

def eval : Formula m → Input m → Bool
  | leaf i, x => x i
  | const b, _ => b
  | gate g l r, x => g (l.eval x) (r.eval x)

def size : Formula m → ℕ
  | leaf _ | const _ => 1
  | gate _ l r => l.size + r.size

def charge (S : Finset (Fin m)) : Formula m → ℕ
  | leaf i => if i ∈ S then 1 else 0
  | const _ => 0
  | gate _ l r => l.charge S + r.charge S

theorem accounting (F : Formula m) (S : ℕ → Finset (Fin m)) (L : ℕ)
    (h : ∀ i ∈ range L, ∀ j ∈ range L, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i ∈ range L, F.charge (S i) ≤ F.size := by
  induction F with
  | const => simp [size,charge]
  | leaf v =>
    simp [size,charge]
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    exact disjoint_left.mp (h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  | gate g l r hl hr => simp only [size,charge,sum_add_distrib]; exact Nat.add_le_add hl hr

variable {S : Finset (Fin m)} {r : I → X → Input m}

theorem fixed (F : Formula m) (hr : Rows S r) (hz : F.charge S = 0) (a : I) (x y : X) :
    F.eval (r a x) = F.eval (r a y) := by
  induction F with
  | const => rfl
  | leaf i => exact hr.outside i (by simpa [charge] using hz) a x y
  | gate g l t hl ht =>
    simp only [charge,Nat.add_eq_zero_iff] at hz
    rw [eval, eval, hl hz.1, ht hz.2]

/-- Unary postcomposition absorbs arbitrarily long paths of gates having
only one surviving child. Only genuine branch points incur a factor four. -/
private theorem coded (F : Formula m) (hr : Rows S r) (hp : 0 < F.charge S) :
    ∃ T : Finset (X → Bool), T.card * 4 ≤ 16 ^ F.charge S ∧
      ∀ a (u : Bool → Bool), (fun x => u (F.eval (r a x))) ∈ T := by
  induction F with
  | const => simp [charge] at hp
  | leaf i =>
    have hi : i ∈ S := by by_contra h; simp [charge,h] at hp
    by_cases h : Nonempty I
    · obtain ⟨a⟩ := h
      refine ⟨univ.image (fun (u : Bool → Bool) x => u (r a x i)), ?_, ?_⟩
      · apply (Nat.mul_le_mul_right 4 card_image_le).trans
        simp [charge,hi]
      · intro b u
        exact mem_image.mpr ⟨u,mem_univ _,funext fun x => congrArg u (hr.inside i hi a b x)⟩
    · exact ⟨∅,by simp,fun a => (h ⟨a⟩).elim⟩
  | gate g l t hl ht =>
    rw [charge] at hp ⊢
    by_cases hX : Nonempty X
    · obtain ⟨y⟩ := hX
      by_cases h : l.charge S = 0
      · obtain ⟨T,hT,mem⟩ := ht (by omega)
        refine ⟨T,by simpa [h],fun a u => ?_⟩
        convert mem a (fun b => u (g (l.eval (r a y)) b)) using 1
        funext x; rw [eval,l.fixed hr h a x y]
      by_cases k : t.charge S = 0
      · obtain ⟨T,hT,mem⟩ := hl (by omega)
        refine ⟨T,by simpa [k],fun a u => ?_⟩
        convert mem a (fun b => u (g b (t.eval (r a y)))) using 1
        funext x; rw [eval,t.fixed hr k a x y]
      obtain ⟨A,ha,ma⟩ := hl (by omega)
      obtain ⟨B,hb,mb⟩ := ht (by omega)
      let code (z : (Bool → Bool) × (X → Bool) × (X → Bool)) (x : X) :=
        z.1 (g (z.2.1 x) (z.2.2 x))
      refine ⟨(univ ×ˢ A ×ˢ B).image code,?_,fun a u => mem_image.mpr
        ⟨(u,_,_),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨ma a id,mb a id⟩⟩,rfl⟩⟩
      apply (Nat.mul_le_mul_right 4 card_image_le).trans
      simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_bool,pow_add]
      exact le_trans (by ring_nf; exact le_rfl) (Nat.mul_le_mul ha hb)
    · have : IsEmpty X := not_nonempty_iff.mp hX
      refine ⟨{fun _ => false},?_,fun _ _ => mem_singleton.mpr (funext fun x => isEmptyElim x)⟩
      rw [card_singleton]
      exact (show 1*4 ≤ 16^1 by decide).trans (Nat.pow_le_pow_right (by decide) hp)

theorem count [Fintype X] (F : Formula m) (hr : Rows S r) (C : Finset I) :
    (restrictions C r F.eval).card ≤ 2 ^ (4 * F.charge S + 1) := by
  by_cases hz : F.charge S = 0
  · let T := (univ : Finset Bool).image (fun b (_ : X) => b)
    have sub : restrictions C r F.eval ⊆ T := by
      intro f hf
      obtain ⟨a,_,rfl⟩ := mem_image.mp hf
      by_cases h : Nonempty X
      · obtain ⟨x⟩ := h
        exact mem_image.mpr ⟨_,mem_univ _,funext fun y => F.fixed hr hz a x y⟩
      · have : IsEmpty X := not_nonempty_iff.mp h
        exact mem_image.mpr ⟨false,mem_univ _,funext fun x => isEmptyElim x⟩
    exact ((card_le_card sub).trans card_image_le).trans (by simp [hz])
  obtain ⟨T,ht,mem⟩ := F.coded hr (Nat.pos_of_ne_zero hz)
  have sub : restrictions C r F.eval ⊆ T := by
    intro f hf; obtain ⟨a,_,rfl⟩ := mem_image.mp hf; exact mem a id
  rw [pow_succ,pow_mul]
  change _ ≤ 16^(F.charge S) * 2
  have := card_le_card sub
  omega
end Formula

/-- Acyclic deterministic program in topological order. Output bits are
terminal destinations and are not charged. -/
structure BP (m N : ℕ) where
  start : Fin N ⊕ Bool
  query : Fin N → Fin m
  edge : Fin N → Bool → Fin N ⊕ Bool
  dag : ∀ i b j, edge i b = .inl j → j < i

namespace BP
variable {N : ℕ} (P : BP m N)

def run (x : Input m) (s : Fin N ⊕ Bool) : Bool :=
  match s with
  | .inr b => b
  | .inl i => run x (P.edge i (x (P.query i)))
termination_by s.elim (fun i => i.val + 1) (fun _ => 0)
decreasing_by
  generalize he : P.edge i (x (P.query i)) = z
  cases z with
  | inr => simp
  | inl j => simpa using P.dag i _ j he

def eval (x : Input m) := P.run x P.start

def nodes (S : Finset (Fin m)) := univ.filter fun i => P.query i ∈ S

theorem accounting (S : ℕ → Finset (Fin m)) (L : ℕ)
    (h : ∀ i ∈ range L, ∀ j ∈ range L, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i ∈ range L, (P.nodes (S i)).card ≤ N := by
  have dis : Set.PairwiseDisjoint (↑(range L)) (fun i => P.nodes (S i)) := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp (h i hi j hj ne)
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [← card_biUnion dis]
  simpa using card_le_univ ((range L).biUnion fun i => P.nodes (S i))

variable {S : Finset (Fin m)} {r : I → X → Input m}

private def liftNode : (↥(P.nodes S) ⊕ Bool) → Fin N ⊕ Bool := Sum.map Subtype.val id
private def level : Fin N ⊕ Bool → ℕ := Sum.elim (fun i => i.val + 1) (fun _ => 0)

private theorem decreases (i : Fin N) (b : Bool) : level (P.edge i b) ≤ i.val := by
  cases he : P.edge i b with
  | inr => simp [level]
  | inl j => exact P.dag i b j he

private theorem skip (hr : Rows S r) (a : I) (s : Fin N ⊕ Bool) :
    ∃ t : ↥(P.nodes S) ⊕ Bool, level (P.liftNode t) ≤ level s ∧
      ∀ x, P.run (r a x) s = P.run (r a x) (P.liftNode t) := by
  by_cases hx : Nonempty X
  · obtain ⟨x⟩ := hx
    induction s using (measure (level (N := N))).wf.induction with
    | h s ih =>
      cases s with
      | inr b => exact ⟨.inr b,le_rfl,fun _ => rfl⟩
      | inl i =>
        by_cases hi : P.query i ∈ S
        · exact ⟨.inl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,le_rfl,fun _ => rfl⟩
        have h := P.decreases i (r a x (P.query i))
        obtain ⟨t,ht,he⟩ := ih _ (Nat.lt_succ_of_le h)
        refine ⟨t,ht.trans (Nat.le_succ_of_le h),fun y => ?_⟩
        rw [run,hr.outside _ hi a y x,he]
  · exact ⟨.inr false,Nat.zero_le _,fun x => (hx ⟨x⟩).elim⟩

theorem count [Fintype X] (hr : Rows S r) (C : Finset I) :
    (restrictions C r P.eval).card ≤ ((P.nodes S).card + 2) ^ (2*(P.nodes S).card+1) := by
  choose jump hlev he using P.skip hr
  let D := ↥(P.nodes S) ⊕ Bool
  let K := Option (↥(P.nodes S) × Bool)
  let dest : K → Fin N ⊕ Bool := fun k => match k with
    | none => P.start
    | some (i,b) => P.edge i.val b
  let code : I → K → D := fun a k => jump a (dest k)
  have same (a b : I) (hc : code a = code b) (x : X) : P.eval (r a x) = P.eval (r b x) := by
    have aux (k : K) : P.run (r a x) (dest k) = P.run (r b x) (dest k) := by
      induction k using (measure (fun k => level (dest k))).wf.induction with
      | h k ih =>
        rw [he a _ x,he b _ x,show jump a (dest k) = jump b (dest k) from congrFun hc k]
        have h := hlev b (dest k)
        cases e : jump b (dest k) with
        | inr c => simp [liftNode,run]
        | inl i =>
          rw [e] at h
          change i.val.val+1 ≤ level (dest k) at h
          change P.run _ (.inl i.val) = P.run _ (.inl i.val)
          rw [run,run,hr.inside _ (mem_filter.mp i.property).2 a b x]
          exact ih (some (i,r b x (P.query i.val))) (Nat.lt_of_succ_le
            ((Nat.succ_le_succ (P.decreases _ _)).trans h))
    exact aux none
  let T := restrictions C r P.eval
  have pick (f : ↥T) : ∃ a, (fun x => P.eval (r a x)) = f.val :=
    (mem_image.mp f.property).imp fun _ h => h.2
  choose rep hrep using pick
  have inj : Function.Injective (fun f => code (rep f)) := by
    intro f g h
    exact Subtype.ext ((hrep f).symm.trans ((funext (same _ _ h)).trans (hrep g)))
  simpa [D,K,Fintype.card_fun,mul_comm,T] using Fintype.card_le_of_injective _ inj
end BP
#print axioms Formula.count
#print axioms BP.count
end
end DivisorProfiles
