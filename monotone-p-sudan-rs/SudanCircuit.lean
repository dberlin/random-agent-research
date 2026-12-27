module
public import SudanTruncate

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Sudan
variable {V : Type}

abbrev Op := ℝ → ℝ → ℝ

def Increasing (φ : Op) := ∀ {a b c d}, a ≤ c → b ≤ d → φ a b ≤ φ c d

def sources (V : Type) : Set (Signal V) := {f | (∃ c, f = fun _ => c) ∨
    ∃ v : V, f = fun x => hit (v ∈ x)}

/-- Straight-line, fan-in-two dataflow. One instruction adds one wire and all
old wires may be reused at no cost. We identify wires with identical values,
not instructions: even adding an identically valued wire counts as a gate. -/
inductive Trace (V : Type) (allow : Op → Prop) : ℕ → Set (Signal V) → Prop where
  | start : Trace V allow 0 (sources V)
  | step {n T f g} : Trace V allow n T → f ∈ T → g ∈ T →
      (φ : Op) → allow φ → Increasing φ →
      Trace V allow (n+1) (insert (fun x => φ (f x) (g x)) T)

def Circuit (n : ℕ) (f : Signal V) : Prop := ∃ T, Trace V (fun _ => True) n T ∧ f ∈ T

def BoolCircuit (n : ℕ) (f : Signal V) : Prop :=
  ∃ T, Trace V (fun φ => φ = min ∨ φ = max) n T ∧ f ∈ T

theorem Trace.relax {a : Op → Prop} {n : ℕ} {T : Set (Signal V)} (t : Trace V a n T) :
    Trace V (fun _ => True) n T := by
  induction t with
  | start => exact .start
  | step _ hf hg φ _ hφ ih => exact .step ih hf hg φ trivial hφ

theorem BoolCircuit.real {n : ℕ} {f : Signal V} (c : BoolCircuit n f) : Circuit n f := by
  obtain ⟨T,t,h⟩ := c
  exact ⟨T,t.relax,h⟩

/-- The finite budgets needed by the DAG argument. -/
structure Budgets (V : Type) [DecidableEq V] (X Y : Law (Finset V)) (k : ℕ)
    (L q : ℕ → ℝ) (ε : ℝ) : Prop where
  width : 1 ≤ k
  layers : ∀ j, 0 ≤ L j
  base : 1 ≤ L 0 ∧ 1 ≤ L 1
  pos : ∀ j, 0 ≤ q j
  spread : Spread X (2*k) q
  cost : 0 ≤ ε
  pluck : ∀ D : DNF V, D.Width (2*k) →
    ∃ E : DNF V, E.Width (2*k) ∧ E.Thin L ∧ D.val ≤ E.val ∧
      Y.pr (fun y => D.val y < E.val y) ≤ D.mass * ε

namespace Budgets
variable [DecidableEq V]
variable {X Y : Law (Finset V)} {k : ℕ} {L q : ℕ → ℝ} {ε : ℝ}

def up (L : ℕ → ℝ) (k : ℕ) (ε : ℝ) : ℝ := 2*k*(∑ j ∈ range (k+1), L j)^2*ε
def down (L q : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Ioc k (2*k), L j * q j

private theorem literal (b : Budgets V X Y k L q ε) (f : Signal V) (hf : f ∈ sources V) :
    ∃ D : DNF V, D.Width k ∧ D.Thin L ∧ D.val = f := by
  rcases hf with ⟨c,rfl⟩ | ⟨v,rfl⟩
  · let D : DNF V := ⟨{∅},by simp,fun _ => c,monotone_const,
        fun _ => ⟨∅,by simp,empty_subset _,rfl⟩⟩
    refine ⟨D, by simp [DNF.Width,D], ?_,rfl⟩
    intro j
    by_cases e : j = 0
    · simpa [D,DNF.layer,e,filter_singleton] using b.base.1
    · simpa [D,DNF.layer,Ne.symm e,filter_singleton] using b.layers j
  · let D : DNF V := ⟨{∅,{v}},by simp,fun x => hit (v ∈ x),
      fun _ _ h => hit_mono fun a => h a,by
        intro x
        by_cases hv : v ∈ x
        · exact ⟨{v}, by simp, singleton_subset_iff.mpr hv, by simp [hv]⟩
        · exact ⟨∅, by simp, empty_subset _, by simp [hv]⟩⟩
    refine ⟨D, by simp [DNF.Width,D,b.width], ?_,rfl⟩
    intro j
    by_cases e : j = 0
    · simpa [D,DNF.layer,e,filter_insert,filter_singleton] using b.base.1
    by_cases i : j = 1
    · simpa [D,DNF.layer,i,filter_insert,filter_singleton] using b.base.2
    · simpa [D,DNF.layer,Ne.symm e,Ne.symm i,filter_insert,filter_singleton] using b.layers j

private theorem gate (b : Budgets V X Y k L q ε) {D E : DNF V}
    (dw : D.Width k) (dt : D.Thin L) (ew : E.Width k) (et : E.Thin L)
    (φ : Op) (inc : Increasing φ) :
    ∃ F : DNF V, F.Width k ∧ F.Thin L ∧
      X.pr (fun x => F.val x < φ (D.val x) (E.val x)) ≤ down L q k ∧
      Y.pr (fun y => φ (D.val y) (E.val y) < F.val y) ≤ up L k ε := by
  let H := D.join E φ inc
  have wh : H.Width (2*k) := DNF.join_width dw ew _ _
  obtain ⟨J,wj,tj,hj,err⟩ := b.pluck H wh
  refine ⟨J.truncate k,J.truncate_width k,tj.truncate k,?_,?_⟩
  · exact (X.pr_mono (fun x hx => lt_of_lt_of_le hx (hj x))).trans
      (DNF.truncate_error wj tj b.spread b.pos)
  · refine (Y.pr_mono (fun x hx => lt_of_lt_of_le hx (J.truncate_le k x))).trans
      (err.trans (mul_le_mul_of_nonneg_right ?_ b.cost))
    have h : H.mass ≤ 2*k*(D.supp.card*E.supp.card) := (DNF.mass_le wh).trans
      (Nat.mul_le_mul_left _ (DNF.join_card D E φ inc))
    have hr : (H.mass : ℝ) ≤ 2*k*((D.supp.card : ℝ)*E.supp.card) := by exact_mod_cast h
    rw [sq]
    exact hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul (dt.card dw) (et.card ew)
      (by positivity) ((Nat.cast_nonneg _).trans (dt.card dw))) (by positivity))

/-- Maintain one shared pair of bad events for the *whole* prefix of the
program, so reconverging paths never charge a gate twice. -/
theorem approximate (b : Budgets V X Y k L q ε) {n : ℕ} {T : Set (Signal V)}
    (t : Trace V (fun _ => True) n T) :
    ∃ U W : Finset V → Prop, X.pr U ≤ n * down L q k ∧ Y.pr W ≤ n * up L k ε ∧
      ∀ f ∈ T, ∃ D : DNF V, D.Width k ∧ D.Thin L ∧
        (∀ x, ¬U x → f x ≤ D.val x) ∧ (∀ x, ¬W x → D.val x ≤ f x) := by
  induction t with
  | start =>
    refine ⟨fun _ => False,fun _ => False,?_,?_,?_⟩
    · rw [X.pr_none (fun _ => id)]; simp
    · rw [Y.pr_none (fun _ => id)]; simp
    · intro f hf
      obtain ⟨D,w,t,e⟩ := b.literal f hf
      exact ⟨D,w,t,by simp [e],by simp [e]⟩
  | @step n T f g _ hf hg φ _ inc ih =>
    obtain ⟨U,W,u,v,a⟩ := ih
    obtain ⟨D,dw,dt,dx,dy⟩ := a f hf
    obtain ⟨E,ew,et,ex,ey⟩ := a g hg
    obtain ⟨F,fw,ft,fx,fy⟩ := b.gate dw dt ew et φ inc
    refine ⟨fun x => U x ∨ F.val x < φ (D.val x) (E.val x),
      fun x => W x ∨ φ (D.val x) (E.val x) < F.val x,?_,?_,?_⟩
    · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (X.pr_or (fun _ h => h)).trans (add_le_add u fx)
    · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (Y.pr_or (fun _ h => h)).trans (add_le_add v fy)
    · intro h hh
      rcases Set.mem_insert_iff.mp hh with rfl | old
      · refine ⟨F,fw,ft,?_,?_⟩
        · intro x hx
          obtain ⟨l,r⟩ := not_or.mp hx
          exact (inc (dx x l) (ex x l)).trans (not_lt.mp r)
        · intro x hx
          obtain ⟨l,r⟩ := not_or.mp hx
          exact (not_lt.mp r).trans (inc (dy x l) (ey x l))
      · obtain ⟨J,jw,jt,jx,jy⟩ := a h old
        exact ⟨J,jw,jt,fun x hx => jx x (not_or.mp hx).1,fun x hx => jy x (not_or.mp hx).1⟩

/-- Output dichotomy. No small-probability conditioning on a width-k term. -/
theorem dichotomy (b : Budgets V X Y k L q ε) {n : ℕ} {f : Signal V}
    (c : Circuit n f) (τ : ℝ) :
    X.pr (fun x => τ ≤ f x) - Y.pr (fun x => τ ≤ f x) ≤ n * up L k ε ∨
    X.pr (fun x => τ ≤ f x) - Y.pr (fun x => τ ≤ f x) ≤
      (∑ j ∈ Ioc 0 k, L j * q j) + n * down L q k := by
  obtain ⟨T,t,hf⟩ := c
  obtain ⟨U,W,u,v,a⟩ := b.approximate t
  obtain ⟨D,w,h,dx,dy⟩ := a f hf
  rcases le_or_gt τ (D.val ∅) with e | e
  · left
    have bad : Y.pr (fun x => ¬ τ ≤ f x) ≤ Y.pr W := by
      apply Y.pr_mono
      intro x hx
      by_contra hn
      exact hx ((e.trans (D.mono (empty_subset _))).trans (dy x hn))
    linarith [Y.pr_compl (fun x => τ ≤ f x),X.pr_one (fun x => τ ≤ f x)]
  · right
    have l := DNF.no_empty w h b.spread b.pos (by omega) e
    have r : X.pr (fun x => τ ≤ f x) ≤ X.pr (fun x => τ ≤ D.val x) + X.pr U := by
      apply X.pr_or
      intro x hx
      exact or_iff_not_imp_right.mpr fun hn => hx.trans (dx x hn)
    exact (sub_le_self _ (Y.pr_nonneg _)).trans (r.trans (add_le_add l u))

end Budgets
end Sudan
