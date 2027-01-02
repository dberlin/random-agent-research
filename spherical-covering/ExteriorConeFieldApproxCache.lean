module

public import ExteriorConeFieldApproxColumns

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.FieldApprox
open Ops Real

/-- One signed word and its structural budget for each retained radial mode.
The two charges are in physical units, including all omitted frequencies. -/
structure Cache where
  rows : List (ℕ × ℤ)
  norm : ℚ
  error : ℚ

def Cache.value (c : Cache) : Contraction.Field where
  data i := let r := c.rows[i]?.getD (0,0); ⟨23,1,r.1,r.2⟩
  norm := c.norm
  error := c.error

def Cache.same (c : Cache) (src : Contraction.Field) : Bool :=
  decide (c.norm = src.norm ∧ c.error = src.error) && (List.range 14).all fun i =>
    let r := c.value.data i
    let d := src.data i
    decide (r.cols = d.cols ∧ r.rows = d.rows ∧ r.budget = d.budget ∧ r.word = d.word)

lemma Cache.transfer {c : Cache} {src : Contraction.Field} {u : ℂ} {X f : ℝ}
    (h : c.same src = true) (hs : src.Correct u X f) : c.value.Correct u X f := by
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨p,r,hp,hn,he⟩⟩ := hs
  refine ⟨p,r,fun i hi => ?_,?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h.2 i (List.mem_range.mpr hi)
    have hd : c.value.data i = src.data i := by
      have heq := congr (congr (congrArg₂ (@Data.mk 53 223) h₁ h₂) h₃) h₄
      exact heq
    rw [hd]
    exact hp i hi
  · simpa only [value, h.1.1] using hn
  · simpa only [value, h.1.2] using he

def zero : Contraction.Field := ⟨fun _ => 0,0,0⟩

lemma zero_correct (u : ℂ) (X : ℝ) : zero.Correct u X 0 := by
  refine ⟨fun _ => 0,fun _ => 0,fun _ _ => ⟨Models.zero,⟨?_,?_⟩,?_⟩,?_,?_⟩ <;> simp [zero]

def Certified (s : Strip) (c : Column) (j : ℕ) (v : Contraction.Field) : Prop :=
  ∀ {n : ℕ} {K : ℝ} {u : ℂ}, s.Covers n K → ‖u‖ = 1 → u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) →
    v.Correct u (xCoord s (√K)) (c.value s n K * (√K/2.45)^j)

theorem certify {s : Strip} {c : Column} {j : ℕ} {v : Cache} {q : Ticks}
    (hc : c.Valid s) (h : v.same (entry s c j q) = true) : Certified s c j v.value :=
  fun hs hu ht => Cache.transfer h (entry_correct hs hu ht c hc j q)

/-- Consecutive certificates, without evaluating the rows when assembling a pack. -/
inductive Chain {α : Type} (P : ℕ → α → Prop) : ℕ → ℕ → List α → Prop
  | nil {i} : Chain P i 0 []
  | cons {i n x xs} : P i x → Chain P (i+1) n xs → Chain P i (n+1) (x::xs)

lemma Chain.get {α : Type} {P : ℕ → α → Prop} {i n : ℕ} {xs : List α}
    (h : Chain P i n xs) (d : α) (j : ℕ) (hj : j < n) : P (i+j) (xs[j]?.getD d) := by
  induction h generalizing j with
  | nil => omega
  | @cons i n x xs hx _ ih =>
    cases j with
    | zero => exact hx
    | succ j =>
      rw [List.getElem?_cons_succ, show i+j.succ = i+1+j by omega]
      exact ih j (by omega)

def rowAt (r : List Contraction.Field) (j : ℕ) := r[j]?.getD zero

def tableAt (b : List (ℕ → Contraction.Field)) (k : ℕ) := b[k]?.getD (fun _ => zero)

def RowOK (s : Strip) (c : ℕ → Column) (k : ℕ) (r : ℕ → Contraction.Field) :=
  ∀ j ≤ k, Certified s (c k) j (r j)

theorem rowOK {s : Strip} {c : ℕ → Column} {k : ℕ} {r : List Contraction.Field}
    (h : Chain (Certified s (c k)) 0 (k+1) r) : RowOK s c k (rowAt r) := by
  intro j hj
  have hrow : Certified s (c k) (0+j) (r[j]?.getD zero) := h.get zero j (Nat.lt_succ_of_le hj)
  rw [Nat.zero_add] at hrow
  exact @hrow

theorem terminal (s : Strip) : RowOK s Column.bQ (degree s) (fun _ => zero) := by
  intro j _ n K u _ _ _
  simpa [Column.value, nextB] using zero_correct u (xCoord s (√K))

theorem tableOK {s : Strip} {c : ℕ → Column} {b : List (ℕ → Contraction.Field)}
    (h : Chain (RowOK s c) 0 (degree s+1) b) {n : ℕ} {K : ℝ} {u : ℂ}
    (hs : s.Covers n K) (hu : ‖u‖ = 1) (ht : u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ)) :
    ∀ k ≤ degree s, ∀ j ≤ k, (tableAt b k j).Correct u (xCoord s (√K))
      ((c k).value s n K * (√K/2.45)^j) := by
  intro k hk j hj
  have hr := h.get (fun _ => zero) k (Nat.lt_succ_of_le hk)
  rw [Nat.zero_add] at hr
  exact hr j hj hs hu ht

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction.FieldApprox
