module

public import Tradeoff
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Finset

/-- A binary segmentation, with each node identified by its leaf set. -/
inductive Partition (r : ℕ) where
  | single : Fin r → Partition r
  | join : Partition r → Partition r → Partition r

namespace Partition
variable {r : ℕ}

def leaves : Partition r → Finset (Fin r)
  | single i => {i}
  | join l u => l.leaves ∪ u.leaves

def Full : Partition r → ℕ → Prop
  | single _, h => h = 0
  | join _ _, 0 => False
  | join l u, h+1 => l.Full h ∧ u.Full h ∧ Disjoint l.leaves u.leaves

def mask (owner : Finset (Fin r) → Bool) : Partition r → Finset (Fin r)
  | single i => if owner {i} then {i} else ∅
  | join l u => l.mask owner ∪ u.mask owner

def count (owner : Finset (Fin r) → Bool) : Partition r → ℕ
  | single i => (owner {i}).toNat
  | join l u => l.count owner + u.count owner + (owner (l.leaves ∪ u.leaves)).toNat

lemma mask_sub (p : Partition r) (o) : p.mask o ⊆ p.leaves := by
  induction p with
  | single i => simp [mask,leaves]
  | join l u il iu => exact union_subset_union il iu

/-- The local hypothesis is stated before pruning, for every deletion
set of size at most `d` within a node, as in the channel bound. -/
def Merges (c : Finset (Fin r) → ℕ) (rate d : ℕ) : Partition r → Prop
  | single _ => True
  | join l u => l.Merges c rate d ∧ u.Merges c rate d ∧
    ∀ R ⊆ l.leaves ∪ u.leaves, R.card ≤ d →
      c ((l.leaves ∪ u.leaves) \ R) ≤ c (l.leaves \ R) + c (u.leaves \ R) + rate * (R.card + 1)

/-- Construct the pruned tree rather than postulating a valid tree of
scores. Deleted leaves and unowned subtrees with no deletions become tips. -/
theorem prune (p : Partition r) (o : Finset (Fin r) → Bool) (c : Finset (Fin r) → ℕ)
    (rate d h : ℕ) (hf : p.Full h) (he : c ∅ ≤ 2) (ho : ∀ I, o I = false → c I ≤ 2)
    (hm : p.Merges c rate d) (hd : (p.mask o).card ≤ d) :
    ∃ t : Tree, t.Valid rate h ∧ t.score = c (p.leaves \ p.mask o) ∧
      t.deletions = (p.mask o).card ∧ t.owners ≤ p.count o := by
  induction p generalizing h with
  | single i =>
    have hz : h = 0 := hf
    subst h
    cases hx : o {i} with
    | false => exact ⟨.tip (c {i}) false,ho _ hx,by simp [Tree.score,leaves,mask,hx],
        by simp [Tree.deletions,mask,hx],Nat.zero_le _⟩
    | true => exact ⟨.tip (c ∅) true,he,by simp [Tree.score,leaves,mask,hx],
        by simp [Tree.deletions,mask,hx],Nat.zero_le _⟩
  | join l u il iu =>
    cases h with
    | zero => exact False.elim hf
    | succ h =>
      obtain ⟨fl,fu,disj⟩ := hf
      obtain ⟨ml,mu,step⟩ := hm
      let R := l.mask o ∪ u.mask o
      let I := l.leaves ∪ u.leaves
      change R.card ≤ d at hd
      have dl := l.mask_sub o
      have du := u.mask_sub o
      have card : R.card = (l.mask o).card + (u.mask o).card :=
        card_union_of_disjoint (disj.mono dl du)
      by_cases stop : o I = false ∧ R = ∅
      · refine ⟨.tip (c I) false,ho I stop.1,?_,?_,Nat.zero_le _⟩
        · change c I = c (I \ R); simp [stop.2]
        · change 0 = R.card; simp [stop.2]
      obtain ⟨tl,vl,sl,el,ol⟩ := il h fl ml (by omega)
      obtain ⟨tu,vu,su,eu,ou⟩ := iu h fu mu (by omega)
      have sd₁ : l.leaves \ R = l.leaves \ l.mask o := by
        ext i
        have h₁ : i ∈ l.leaves → i ∉ u.mask o := fun hi => disjoint_left.mp (disj.mono_right du) hi
        simp only [R,mem_sdiff,mem_union]; tauto
      have sd₂ : u.leaves \ R = u.leaves \ u.mask o := by
        ext i
        have h₂ : i ∈ u.leaves → i ∉ l.mask o := fun hi => disjoint_left.mp (disj.symm.mono_right dl) hi
        simp only [R,mem_sdiff,mem_union]; tauto
      have cost := step R (union_subset_union dl du) hd
      rw [sd₁,sd₂,← sl,← su,card,← el,← eu] at cost
      have pay : 1 ≤ (o I).toNat + (tl.deletions + tu.deletions) := by
        cases hx : o I with
        | true => simp
        | false =>
          have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr (fun e => stop ⟨hx,e⟩))
          omega
      refine ⟨.fork (c (I \ R)) (o I) tl tu,⟨vl,vu,pay,cost⟩,rfl,?_,?_⟩
      · exact (congrArg₂ (· + ·) el eu).trans card.symm
      · exact Nat.add_le_add_right (Nat.add_le_add ol ou) _
end Partition

/-- The random variable is uniform on the restricted marked set `X`. -/
structure Law {m r w : ℕ} (L : Lists m r w) where
  X : Finset (Input m)
  live : Finset (Fin m)
  marked : X ⊆ L.domain
  fixed : ∀ x ∈ X, ∀ y ∈ X, ∀ j ∉ live, x j = y j

namespace Law
variable {m r w : ℕ} {L : Lists m r w} (μ : Law L)

abbrev Pair (m : ℕ) := Input m × Fin m

def cell (x : Input m) (I : Finset (Fin r)) : Finset (Input m) := by
  classical
  exact μ.X.filter fun y => ∀ i ∈ I, L.first x i = L.first y i

def minority (a : Pair m) (I : Finset (Fin r)) : ℝ :=
  let X := μ.cell a.1 I
  (min ((X.filter fun y => y a.2 = true).card) ((X.filter fun y => y a.2 = false).card) : ℕ) /
    (X.card:ℝ)

def owner (a : Pair m) (I : Finset (Fin r)) : Bool := by
  classical
  exact decide (μ.minority a I ≤ 1/4)

def score (H : ℕ) (a : Pair m) (I : Finset (Fin r)) :=
  if μ.minority a I = 0 then H else min H ⌈-log (μ.minority a I) / log 2⌉₊

theorem low {a : Pair m} {I : Finset (Fin r)} (H : ℕ) (h : μ.owner a I = false) :
    μ.score H a I ≤ 2 := by
  classical
  have hi : (1:ℝ)/4 < μ.minority a I := by simpa [owner] using h
  have hp : 0 < μ.minority a I := by linarith
  have hd := log_le_log (by norm_num : (0:ℝ) < 1/4) hi.le
  rw [one_div,log_inv,show (4:ℝ) = 2^2 by norm_num,log_pow] at hd
  unfold score
  rw [ite_eq_right hp.ne']
  apply min_le_of_right_le
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : 0 < log 2)]
  push_cast at hd ⊢
  linarith

theorem score_lt {a : Pair m} {I : Finset (Fin r)} {H : ℕ} (h : μ.score H a I < H) :
    exp (-(H * log 2)) < μ.minority a I := by
  have hn : μ.minority a I ≠ 0 := by intro he; simp [score,he] at h
  have hp : 0 < μ.minority a I := lt_of_le_of_ne (by unfold minority; positivity) hn.symm
  unfold score at h
  rw [ite_eq_right hn, min_lt_iff] at h
  have hb := h.resolve_left (lt_irrefl _)
  have ht : -log (μ.minority a I) / log 2 < (H:ℝ) := (Nat.le_ceil _).trans_lt (by exact_mod_cast hb)
  rw [div_lt_iff₀ (by positivity : 0 < log 2)] at ht
  rw [← log_lt_log_iff (exp_pos _) hp, log_exp]; linarith

theorem varies {a : Pair m} {R : Finset (Fin r)} (h : 0 < μ.minority a (univ \ R)) :
    ∃ y ∈ μ.X, L.SameWhite R a.1 y ∧ a.1 a.2 ≠ y a.2 := by
  classical
  by_contra! hn
  let Y := μ.cell a.1 (univ \ R)
  have eq (y) (hy : y ∈ Y) : a.1 a.2 = y a.2 := by
    obtain ⟨hy,hs⟩ := mem_filter.mp hy
    exact hn y hy (fun i hi => hs i (mem_sdiff.mpr ⟨mem_univ _,hi⟩))
  have zero (b : Bool) (hb : a.1 a.2 ≠ b) : (Y.filter fun y => y a.2 = b).card = 0 := by
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun y hy he => hb ((eq y hy).trans he)
  unfold Y at zero
  cases hx : a.1 a.2 with
  | true => simp [minority, zero false (by simp [hx])] at h
  | false => simp [minority, zero true (by simp [hx])] at h

/-- The event charged in the entropy step, before any mask has been fixed. -/
structure Regular (a : Pair m) (p : Partition r) (s d : ℕ) : Prop where
  empty : μ.owner a ∅ = false
  leaf : (p.mask (μ.owner a)).card ≤ d
  owners : p.count (μ.owner a) ≤ d*(s+1)
  merges : p.Merges (μ.score (128*d*(s+1)^2) a) (16*s) d

theorem regular_minority {a : Pair m} {p : Partition r} {s d : ℕ} (hd : 1 ≤ d)
    (hf : p.Full s) (hr : μ.Regular a p s d) :
    exp (-((128*d*(s+1)^2 : ℕ) * log 2)) < μ.minority a (p.leaves \ p.mask (μ.owner a)) := by
  let H := 128*d*(s+1)^2
  obtain ⟨t,ok,eq,del,own⟩ := p.prune (μ.owner a) (μ.score H a) (16*s) d s hf
    (μ.low H hr.empty) (fun _ => μ.low H) hr.merges hr.leaf
  apply μ.score_lt (H := H)
  rw [← eq]
  exact Tree.below_cap s d hd t ok (own.trans hr.owners) (del.le.trans hr.leaf)

/-- The padded-list count pays for the deletion mask only once. -/
lemma mask_count (S : Finset (Finset (Fin r))) (d : ℕ) (h : ∀ R ∈ S, R.card ≤ d) :
    S.card ≤ (r+1)^d := by
  classical
  let decode := fun f : Fin d → Option (Fin r) => univ.filter fun i => ∃ k, f k = some i
  have sub : S ⊆ univ.image decode := by
    intro R hR
    let e := Fintype.equivFin ↥R
    let f : Fin d → Option (Fin r) := fun i =>
      if hi : i.val < Fintype.card ↥R then some (e.symm ⟨i.val,hi⟩).val else none
    refine mem_image.mpr ⟨f,mem_univ _,?_⟩
    ext i
    simp only [decode,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      unfold f at hj
      split at hj
      · obtain rfl := Option.some.inj hj
        exact Subtype.property _
      · cases hj
    · intro hi
      let j := e ⟨i,hi⟩
      have hj : j.val < d := j.isLt.trans_le (by simpa using h R hR)
      refine ⟨⟨j.val,hj⟩,?_⟩
      unfold f
      rw [dite_eq_left j.isLt]
      simp [j]
  simpa using (card_le_card sub).trans card_image_le

def useful (R : Finset (Fin r)) (H : ℕ) : Finset (Pair m) := by
  classical
  exact (μ.X ×ˢ μ.live).filter fun a => exp (-(H * log 2)) < μ.minority a (univ \ R)

/-- A single set of deleted segments leaves many actual positive-minority
posteriors. The input-dependent masks were not assumed independent of X. -/
theorem common_mask {p : Partition r} {s d : ℕ} (hd : 1 ≤ d)
    (hf : p.Full s) (root : p.leaves = univ)
    (G : Finset (Pair m)) (hne : G.Nonempty) (hsub : G ⊆ μ.X ×ˢ μ.live)
    (hgood : ∀ a ∈ G, μ.Regular a p s d) :
    ∃ R : Finset (Fin r), R.card ≤ d ∧
      G.card ≤ (r+1)^d * (μ.useful R (128*d*(s+1)^2)).card := by
  classical
  let f := fun a => p.mask (μ.owner a)
  have small (R) (hR : R ∈ G.image f) : R.card ≤ d := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hR
    exact (hgood a ha).leaf
  obtain ⟨R,hR,hh⟩ := fix_mask G (G.image f) f (fun _ h => mem_image_of_mem _ h) (hne.image f)
  refine ⟨R,small R hR,hh.trans (Nat.mul_le_mul (mask_count _ _ small) (card_le_card ?_))⟩
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  have hu := μ.regular_minority hd hf (hgood a ha)
  rw [root, show p.mask (μ.owner a) = R from he] at hu
  exact mem_filter.mpr ⟨hsub ha,hu⟩

#print axioms common_mask
#print axioms regular_minority
end Law
end GrowingBudget
