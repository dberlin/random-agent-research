module

public import PureSites
public import PureLower
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PureWords
open Classical

/-- Only the first two axes share labels. The last two are separately tagged
copies of `SiteWord n`, private to their respective axes. -/
abbrev Array4 (n : ℕ) (F : Type*) := Fin n → Fin n → SiteWord n → SiteWord n → F

variable {F : Type*} [Field F] {n : ℕ}

/-- A single list of pure words, tested only on the indicated pairs.
The other two sides are full: restriction of a presentation is free. -/
def Presents (T : Array4 n F) (R : Fin n → Fin n → Prop) (t : ℕ) : Prop :=
  ∃ (a b : Fin t → Fin n → F) (c d : Fin t → SiteWord n → F),
    ∀ i j, R i j → ∀ u v, T i j u v = ∑ l, a l i * b l j * c l u * d l v

private theorem full (T : Array4 n F) : ∃ t, Presents T (fun _ _ => True) t := by
  let I := Fin n × Fin n × SiteWord n
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun l i => if i = (e l).1 then 1 else 0,
    fun l j => if j = (e l).2.1 then 1 else 0,
    fun l u => if u = (e l).2.2 then 1 else 0,
    fun l v => T (e l).1 (e l).2.1 (e l).2.2 v, ?_⟩
  intro i j _ u v
  let g (p : I) := (if i = p.1 then (1 : F) else 0) * (if j = p.2.1 then 1 else 0) *
    (if u = p.2.2 then 1 else 0) * T p.1 p.2.1 p.2.2 v
  change T i j u v = ∑ l, g (e l)
  rw [Equiv.sum_comp e g]
  simp [I, Fintype.sum_prod_type, g, ite_mul]

theorem boxes (T : Array4 n F) : ∃ t, ∀ X Y : Set (Fin n), Disjoint X Y →
    Presents T (fun i j => i ∈ X ∧ j ∈ Y) t := by
  obtain ⟨t,a,b,c,d,h⟩ := full T
  exact ⟨t,fun _ _ _ => ⟨a,b,c,d,fun i j _ => h i j trivial⟩⟩

theorem outside (T : Array4 n F) : ∃ t, Presents T (· ≠ ·) t := by
  obtain ⟨t,a,b,c,d,h⟩ := full T
  exact ⟨t,a,b,c,d,fun i j _ => h i j trivial⟩

/-- Least uniform length on disjoint boxes, with separate factors per box.
Shorter presentations can be padded by zero terms. -/
def disjointRank (T : Array4 n F) : ℕ := Nat.find (boxes T)

/-- Least length agreeing off the collision diagonal, with no constraint on
its diagonal values. Evaluating the same words there gives a completion. -/
def essentialRank (T : Array4 n F) : ℕ := Nat.find (outside T)

theorem disjoint_spec (T : Array4 n F) (X Y : Set (Fin n)) (h : Disjoint X Y) :
    Presents T (fun i j => i ∈ X ∧ j ∈ Y) (disjointRank T) :=
  Nat.find_spec (boxes T) X Y h

theorem essential_spec (T : Array4 n F) : Presents T (· ≠ ·) (essentialRank T) :=
  Nat.find_spec (outside T)

/-- Ordinary tensor rank in order four, over the given field without extending it. -/
theorem separation (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) :
    ∃ T : Array4 n F, 0 < disjointRank T ∧ disjointRank T ≤ 4 ^ n ∧
      n * 4 ^ n ≤ 2 * essentialRank T + 2 * 4 ^ n := by
  obtain ⟨A,B,w,hc,hs,hone,hcut⟩ := Sites.exists_cut_sites (F := F) (n := n)
  let T : Array4 n F := fun i j u v => (A i * B j) u v
  have card : Fintype.card (SiteWord n) = 4 ^ n := by simp [SiteWord]
  refine ⟨T, ?_, ?_, ?_⟩
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have hx := disjoint_spec T {i} {j} (Set.disjoint_singleton.mpr hij)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hx
    obtain ⟨a,b,c,d,he⟩ := hx
    have bad := he i j ⟨rfl,rfl⟩ (fun _ => 1) (fun _ => 1)
    simp [T, hone i j hij] at bad
  · rw [← card]
    apply Nat.find_min' (boxes T)
    intro X Y hxy
    obtain ⟨C,D,_,he⟩ := hcut X
    let e := (Fintype.equivFin (SiteWord n)).symm
    refine ⟨fun l => w (e l), fun l => w (e l), fun l u => C u (e l),
      fun l v => D (e l) v, ?_⟩
    intro i j h u v
    exact (he i h.1 j (hxy.notMem_of_mem_right h.2) u v).trans
      (Equiv.sum_comp e (fun l => w l i * w l j * C u l * D l v)).symm
  · obtain ⟨a,b,c,d,h⟩ := essential_spec T
    rw [← card]
    exact lower A B a b c d hc hs h

/-- No positive real constant in the direction of Conjecture 11.7 works,
even for a single fixed field and the partition into four singletons. -/
theorem counterexample (F : Type*) [Field F] (D : ℝ) (hD : 0 < D) :
    ∃ (n : ℕ) (T : Array4 n F), 0 < disjointRank T ∧
      (disjointRank T : ℝ) < D * essentialRank T := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / D)
  obtain ⟨T,hp,hu,hl⟩ := separation F (2*k+2) (by omega)
  refine ⟨_,T,hp,?_⟩
  rw [Nat.add_mul, Nat.mul_assoc] at hl
  have hb : k * disjointRank T ≤ essentialRank T :=
    (Nat.mul_le_mul_left k hu).trans (by omega)
  have hb' : (k : ℝ) * disjointRank T ≤ essentialRank T := by exact_mod_cast hb
  have hx : (0 : ℝ) < disjointRank T := by exact_mod_cast hp
  have hd := (div_lt_iff₀ hD).mp hk
  exact lt_of_lt_of_le (show (disjointRank T : ℝ) < D * ((k : ℝ) * disjointRank T) by
    linarith only [mul_lt_mul_of_pos_right hd hx]) (mul_le_mul_of_nonneg_left hb' hD.le)

end PureWords
end
