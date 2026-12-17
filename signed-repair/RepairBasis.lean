module
public import RepairCore
@[expose] public section
noncomputable section
namespace SignedRepair
open Finset
variable {I : Type} [DecidableEq I]

def Span (Z : Finset (Row I)) (v : Vec I) (n : ℕ) : Prop :=
  ∃ a : Row I → ℤ, (∀ r ∈ Z, |a r| ≤ (n : ℤ)) ∧ ∀ t, (∑ r ∈ Z, (a r : ℝ) * e r t) = v t

namespace Span
variable {Z : Finset (Row I)} {v u : Vec I} {n m : ℕ}

theorem row {r : Row I} (hr : r ∈ Z) : Span Z (e r) 1 := by
  refine ⟨fun x => if r = x then 1 else 0, fun x _ => ?_, fun t => ?_⟩
  · by_cases h : r = x <;> simp [h]
  · simp [ite_mul, sum_ite_eq, hr]

theorem zero : Span Z 0 0 := by exact ⟨fun _ => 0, by simp, by simp⟩

theorem mono (h : Span Z v n) (h' : n ≤ m) : Span Z v m := by
  obtain ⟨a, ha, hv⟩ := h
  exact ⟨a, fun x hx => (ha x hx).trans (by exact_mod_cast h'), hv⟩

theorem add (h : Span Z v n) (g : Span Z u m) : Span Z (v + u) (n + m) := by
  obtain ⟨a, ha, hv⟩ := h
  obtain ⟨b, hb, hu⟩ := g
  refine ⟨fun x => a x + b x, fun x hx => ?_, fun t => ?_⟩
  · rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (ha x hx) (hb x hx))
  · simp only [Int.cast_add, add_mul, sum_add_distrib, hv, hu, Pi.add_apply]

theorem sub (h : Span Z v n) (g : Span Z u m) : Span Z (v - u) (n + m) := by
  obtain ⟨a, ha, hv⟩ := h
  obtain ⟨b, hb, hu⟩ := g
  refine ⟨fun x => a x - b x, fun x hx => ?_, fun t => ?_⟩
  · rw [Nat.cast_add]; exact (abs_sub _ _).trans (add_le_add (ha x hx) (hb x hx))
  · simp only [Int.cast_sub, sub_mul, sum_sub_distrib, hv, hu, Pi.sub_apply]

theorem scale (h : Span Z v n) (k : ℕ) : Span Z (fun t => (k : ℝ) * v t) (k * n) := by
  obtain ⟨a, ha, hv⟩ := h
  refine ⟨fun x => k * a x, fun x hx => ?_, fun t => ?_⟩
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (ha x hx) (Int.natCast_nonneg k)
  · simp only [Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sum, hv]

theorem total (S : Finset I) (f : I → Vec I) (h : ∀ i ∈ S, Span Z (f i) n) :
    Span Z (∑ i ∈ S, f i) (S.card * n) := by
  induction S using Finset.induction_on with
  | empty => simpa using (zero (Z := Z))
  | @insert i S hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi]
    exact ((h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))).mono
      (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
end Span

namespace Game
variable [Fintype I]
variable (G : Game I)

def Free (S : Finset I) := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.q i j = 0

def Link (i j : I) := i ≠ j ∧ G.q i j = 0 ∧ G.w i + G.w j = G.K

def Ordinary (s i : I) := ∃ j, G.Link s j ∧ G.Link i j

structure Frame (s : I) (D : Finset I) : Prop where
  anchor : G.w s = 1
  split : ∀ i, G.Ordinary s i ∨ G.Link s i
  clique : G.Free D
  ordinary : ∀ i ∈ D, G.Ordinary s i
  full : G.W D = G.K
  cover : ∀ i j, i ≠ j → G.q i j ≠ 0 → ∃ k, i ≠ k ∧ j ≠ k ∧ G.q i k = 0 ∧ G.q j k = 0 ∧
    G.w i + G.w j + G.w k = G.K + G.q i j

/-- An explicit list of candidates, including all the required triples.
    Repeated indices and repeated rows are harmless (Finset deduplicates). -/
def small : Finset (Finset I) :=
  {∅} ∪ univ.image (fun t : I × I × I => ({t.1,t.2.1,t.2.2} : Finset I))

def candidates (D : Finset I) : Finset (Row I) := univ ×ˢ (univ ×ˢ insert D small)

def tight (r : Row I) : Prop := match r.1,r.2.1 with
  | false,false => G.W r.2.2 + G.Q r.2.2 = 0
  | true,true => G.W r.2.2 = G.K + G.Q r.2.2
  | _,_ => G.Q r.2.2 = 0
instance (r : Row I) : Decidable (G.tight r) := by
  rcases r with ⟨a,b,S⟩; cases a <;> cases b <;> unfold tight <;> simp only <;> infer_instance

def Z (D : Finset I) := (candidates D).filter G.tight

theorem memZ (D : Finset I) (r : Row I) :
    r ∈ G.Z D ↔ (r.2.2 = D ∨ r.2.2 ∈ small) ∧ G.score r = 0 := by
  rcases r with ⟨a,b,S⟩
  simp only [Z, candidates, mem_filter, mem_product, mem_univ, true_and, mem_insert]
  apply and_congr_right
  intro _
  cases a <;> cases b <;> simp [tight, score, x, lookup]
  · norm_cast; omega
  · constructor
    · intro h; rw [h]; push_cast; ring
    · intro h; have : (G.W S : ℝ) = G.K + (G.Q S : ℝ) := by linarith
      exact_mod_cast this

theorem szero : (∅ : Finset I) ∈ small := by simp [small]
theorem striple (i j k : I) : ({i,j,k} : Finset I) ∈ small :=
  mem_union_right _ (mem_image.mpr ⟨(i,j,k), mem_univ _, rfl⟩)
theorem spair (i j : I) : ({i,j} : Finset I) ∈ small := by simpa using striple i j j
theorem ssingle (i : I) : ({i} : Finset I) ∈ small := by simpa using spair i i

variable {G} {s : I} {D : Finset I}

def pivot (s : I) := e (true,true,(∅ : Finset I)) - e (true,true,{s})

local notation "R" => G.F (pivot s)
local notation "A" => G.L (pivot s)
local notation "P" => G.P (pivot s)
local notation "Z₀" => G.Z D

theorem basisRow {r : Row I} (h : r ∈ G.Z D) : Span (G.Z D) (G.F (pivot s) r) 1 := by
  have he : G.F (pivot s) r = e r := by funext t; simp [F, ((G.memZ D _).mp h).2]
  rw [he]; exact Span.row h

theorem lowEmpty (G : Game I) (D : Finset I) (a b : Bool) (h : a = false ∨ b = false) :
    (a,b,∅) ∈ G.Z D := by
  apply (G.memZ D _).mpr
  refine ⟨.inr szero, ?_⟩
  rcases h with rfl | rfl <;> simp [score, W, x, lookup]

theorem midOne (G : Game I) (D : Finset I) (a : Bool) (i : I) : (a,!a,{i}) ∈ G.Z D := by
  apply (G.memZ D _).mpr
  refine ⟨.inr (ssingle _), ?_⟩
  cases a <;> simp [score, x, lookup]

theorem midL (G : Game I) (D : Finset I) (s : I) (a : Bool) (i : I) :
    Span (G.Z D) (G.L (pivot s) a (!a) i) 2 := by
  exact (basisRow (s := s) (G.midOne D a i)).sub (basisRow (G.lowEmpty D a (!a) (by cases a <;> simp)))

theorem freeP (G : Game I) (D : Finset I) (s i j : I) (h : i ≠ j) (hf : G.q i j = 0) :
    Span (G.Z D) (G.P (pivot s) i j) 4 := by
  have hr : (false,true,{i,j}) ∈ G.Z D := by
    apply (G.memZ D _).mpr
    exact ⟨.inr (spair _ _), by simp [score,x,lookup,G.Q_two _ _ h,hf]⟩
  have eq := G.F_ins (pivot s) false true i {j} (by simp [h])
  rw [sum_singleton] at eq
  rw [show G.P (pivot s) i j = G.F (pivot s) (false,true,{i,j}) -
      G.F (pivot s) (false,true,{j}) - G.L (pivot s) false true i by rw [eq]; abel]
  exact ((basisRow hr).sub (basisRow (G.midOne D false j))).sub (G.midL D s false i)

theorem linkSum (D : Finset I) (s : I) {i j : I} (h : G.Link i j) :
    Span (G.Z D) (G.F (pivot s) (true,true,∅) + G.L (pivot s) true true i +
      G.L (pivot s) true true j) 5 := by
  obtain ⟨hn, hf, hw⟩ := h
  have hr : (true,true,{i,j}) ∈ G.Z D := by
    apply (G.memZ D _).mpr
    refine ⟨.inr (spair _ _), ?_⟩
    rw [G.score_top, G.Q_two i j hn, hf, W, sum_insert (by simp [hn]), sum_singleton, hw]; simp
  have eq := G.F_ins (pivot s) true true i {j} (by simp [hn])
  rw [sum_singleton] at eq
  have hid : G.F (pivot s) (true,true,∅) + G.L (pivot s) true true i +
      G.L (pivot s) true true j = G.F (pivot s) (true,true,{i,j}) - G.P (pivot s) i j := by
    rw [eq]; unfold L; abel
  rw [hid]; exact (basisRow hr).sub (G.freeP D s i j hn hf)

namespace Frame
variable (f : G.Frame s D)
include f

theorem anchorL : A true true s = 0 := by
  funext t
  simp only [L, Pi.sub_apply, F, G.score_top, W, sum_singleton, sum_empty, f.anchor,
    Q_one, Q_empty, Nat.cast_zero, Nat.cast_one, pivot, Pi.zero_apply]
  ring

theorem ordL {i : I} (h : G.Ordinary s i) : Span Z₀ (A true true i) 10 := by
  obtain ⟨j, hs, hi⟩ := h
  have hh := (linkSum D s hi).sub (linkSum D s hs)
  rw [f.anchorL] at hh
  convert hh using 1
  abel

theorem block (S : Finset I) (h : G.Free S) (ho : ∀ i ∈ S, G.Ordinary s i) :
    Span Z₀ (R (true,true,S) - R (true,true,∅)) (S.card * (10 + 4 * S.card)) := by
  induction S using Finset.induction_on with
  | empty => simp; exact Span.zero
  | @insert i S hi ih =>
    have sub := subset_insert i S
    have hr := ih (fun j hj k hk => h j (sub hj) k (sub hk)) (fun j hj => ho j (sub hj))
    have hp := Span.total S (P i) (fun j hj => G.freeP D s i j
      (by rintro rfl; contradiction) (h i (mem_insert_self _ _) j (sub hj) (by rintro rfl; contradiction)))
    rw [G.F_ins _ _ _ _ _ hi, card_insert_of_notMem hi, add_sub_right_comm,
      add_sub_right_comm]
    exact ((hr.add (f.ordL (ho i (mem_insert_self _ _)))).add hp).mono (by nlinarith)

def stage (n : ℕ) := 1 + n * (10 + 4*n)

theorem top : Span Z₀ (R (true,true,∅)) (stage (Fintype.card I)) := by
  have hr : (true,true,D) ∈ Z₀ := by
    apply (G.memZ D _).mpr
    refine ⟨.inl rfl, ?_⟩
    rw [G.score_top, f.full, Q, pairs_zero _ _ f.clique]; simp
  have h := (basisRow (s := s) hr).sub (f.block D f.clique f.ordinary)
  rw [sub_sub_cancel] at h
  exact h.mono (by unfold stage; have := card_le_univ D; gcongr)

theorem allL (i : I) : Span Z₀ (A true true i) (stage (Fintype.card I) + 10) := by
  rcases f.split i with h | h
  · exact (f.ordL h).mono (by omega)
  have ht := (linkSum D s h).sub f.top
  rw [f.anchorL, add_zero, add_sub_cancel_left] at ht
  exact ht.mono (by omega)

theorem allP (i j : I) (h : i ≠ j) :
    Span Z₀ (P i j) (4 * stage (Fintype.card I) + 39) := by
  by_cases he : G.q i j = 0
  · exact (G.freeP D s i j h he).mono (by omega)
  obtain ⟨k,hik,hjk,hi,hj,hw⟩ := f.cover i j h he
  have hr : (true,true,{i,j,k}) ∈ Z₀ := by
    apply (G.memZ D _).mpr
    refine ⟨.inr (striple _ _ _), ?_⟩
    rw [G.score_top, G.Q_three i j k h hik hjk, hi, hj, W, sum_insert (by simp [h,hik]),
      sum_insert (by simp [hjk]), sum_singleton, ← Nat.add_assoc, hw]; push_cast; ring
  have id : P i j = R (true,true,{i,j,k}) - R (true,true,∅) - A true true i -
      A true true j - A true true k - P i k - P j k := by
    rw [G.F_ins _ _ _ i _ (by simp [h,hik]), G.F_ins _ _ _ j _ (by simp [hjk]),
      sum_insert (by simp [hjk]), sum_singleton, sum_singleton]
    unfold L; abel
  rw [id]
  exact (((((((basisRow hr).sub f.top).sub (f.allL i)).sub (f.allL j)).sub (f.allL k)).sub
    (G.freeP D s i k hik hi)).sub (G.freeP D s j k hjk hj)).mono (by omega)

theorem interpolate (r : Row I) :
    Span Z₀ (R r) (200 * (Fintype.card I + 2)^4) := by
  let n := Fintype.card I
  let d := stage n
  rcases r with ⟨a,b,S⟩
  have emp : Span Z₀ (R (a,b,∅)) d := by
    by_cases h : a = false ∨ b = false
    · exact (basisRow (G.lowEmpty D a b h)).mono (by unfold d stage; omega)
    · simp at h; rw [h.1,h.2]; exact f.top
  have lin (i : I) : Span Z₀ (A a b i) (d + 14) := by
    cases a <;> cases b
    · rw [G.L_mix]
      exact (((G.midL D s false i).add (G.midL D s true i)).sub (f.allL i)).mono
        (by unfold d n; omega)
    · exact (G.midL D s false i).mono (by omega)
    · exact (G.midL D s true i).mono (by omega)
    · exact (f.allL i).mono (by unfold d n; omega)
  have aux (T : Finset I) :
      Span Z₀ (R (a,b,T)) (d + T.card * (d + 14 + n * (4*d + 39))) := by
    induction T using Finset.induction_on with
    | empty => simpa using emp
    | @insert i T hi ih =>
      have hp := Span.total T (P i) (fun j hj => f.allP i j (by rintro rfl; contradiction))
      have hp' := hp.mono (Nat.mul_le_mul_right _ (card_le_univ T))
      rw [G.F_ins _ _ _ _ _ hi, card_insert_of_notMem hi]
      exact ((ih.add (lin i)).add hp').mono (by unfold d n; rw [Nat.add_mul, Nat.one_mul]; omega)
  apply (aux S).mono
  apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ S)) _)
  unfold d n stage
  ring_nf
  gcongr <;> norm_num

theorem certificate {y : Row I} (hy : G.score y = -1) :
    Span Z₀ (e z + fun t => (G.M : ℝ) * e y t) (1000 * (Fintype.card I + 2)^4 * (1 + G.M)) := by
  have id : e z + (fun t => (G.M : ℝ) * e y t) = R z + (fun t => (G.M : ℝ) * R y t) := by
    funext t; simp only [Pi.add_apply, F, G.score_z, hy]; ring
  rw [id]
  exact ((f.interpolate z).add ((f.interpolate y).scale G.M)).mono (by ring_nf; gcongr <;> norm_num)
end Frame
end Game
end SignedRepair
