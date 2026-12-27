module

public import FormulaComposition.CountSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {ι : Type} {k m u n d L : ℕ} {R : Tables k (Bits u)} {δ p q v e : ℝ}

/-- One piece at each selector value. A pin may use a different selector
for each output row; all selectors share *one* formula description. -/
abbrev Family (ι : Type) (k u : ℕ) := ι → Piece k u
abbrev Routing (ι : Type) (k m u : ℕ) := ι → Input k u → Input m u

def route (F : Routing ι k m u) (A : Piece m u) : Family ι k u := fun i x => A (F i x)

def link (f : Rule) (A B : Family ι k u) : Family ι k u := fun i => Count.bind f (A i) (B i)

def joined (f : Option Rule) (A B : Family ι k u) : Family ι k u := fun i => joint f (A i) (B i)

def Pin (d : ℕ) (R : Tables k (Bits u)) (A : Family ι k u) (i : Fin k) := ∃ a, Pins d R (A a) i

def Except (d : ℕ) (R : Tables k (Bits u)) (A : Family ι k u) (J : Finset (Fin k)) :=
  ∀ i ∉ J, Pin d R A i

def Faces (R : Tables k (Bits u)) (δ : ℝ) (A : Family ι k u) :=
  ∀ I : Finset (Fin k), I.card ≤ 3 → ∃ a, Near R δ I (A a)

def Sound (F : Routing ι k m u) (d L : ℕ) (v e : ℝ) (R : Tables k (Bits u)) :=
  ∀ n ≤ L, ∀ l ≤ L, ∀ (J K : Finset (Fin k)) (A B : Piece m u) (f : Option Rule),
    Can n A → Can l B → Except d R (route F A) J → Except d R (route F B) J →
    Except d R (route F (joint f A B)) K →
    2 * (k : ℝ) - J.card - K.card - 2*e ≤ n*v + l*v

variable {A B C : Family ι k u} {F : Routing ι k m u}

theorem Faces.pins (h : Faces R δ A) (sc : Scale u d δ p q) (i : Fin k) : Pin d R A i := by
  obtain ⟨a,ha⟩ := h {i} (by simp)
  exact ⟨a,ha.pin (mem_singleton_self i) (sc.pin (sc.mono.1.trans sc.mono.2))⟩

theorem Faces.one {f : Rule} (h : Faces R δ (link f A B)) (sc : Scale u d δ p q)
    {i j : Fin k} (hm : ¬Pin d R A i) (hne : j ≠ i) : Pin d R B j := by
  obtain ⟨a,ha⟩ := h {i,j} (by have := card_insert_le i {j}; simp at this; omega)
  have hn : Near R p {j} (B a) := ha.pass (by simp : i ∈ _) (by simp [hne]) sc.first
    (fun hx => hm ⟨a,hx⟩) f (fun _ => rfl)
  exact ⟨a,hn.pin (mem_singleton_self j) (sc.pin sc.mono.2)⟩

theorem Faces.two {f g : Rule} (h : Faces R δ (link f C (link g A B))) (sc : Scale u d δ p q)
    {i j l : Fin k} (hc : ¬Pin d R C i) (ha : ¬Pin d R A j)
    (hji : j ≠ i) (hli : l ≠ i) (hlj : l ≠ j) : Pin d R B l := by
  obtain ⟨a,hh⟩ := h {i,j,l} (by
    have := card_insert_le i {j,l}; have := card_insert_le j {l}
    simp only [card_singleton] at *; omega)
  have hn : Near R p {j,l} (link g A B a) := hh.pass (by simp : i ∈ _) (by simp [hji,hli])
    sc.first (fun hx => hc ⟨a,hx⟩) f (fun _ => rfl)
  have ht : Near R q {l} (B a) := hn.pass (by simp : j ∈ _) (by simp [hlj]) sc.second
    (fun hx => ha ⟨a,hx⟩) g (fun _ => rfl)
  exact ⟨a,ht.pin (mem_singleton_self l) sc.last⟩

/-- If the context misses two rows and each child misses a row, the two
children both pin all but two rows, and together pin every row. -/
theorem common {f g : Rule} (sc : Scale u d δ p q)
    (hab : Faces R δ (link f C (link g A B))) (hba : Faces R δ (link f C (link g B A)))
    (hc : ∃ i j, i ≠ j ∧ ¬Pin d R C i ∧ ¬Pin d R C j)
    (ha : ∃ i, ¬Pin d R A i) (hb : ∃ i, ¬Pin d R B i) :
    ∃ J : Finset (Fin k), J.card ≤ 2 ∧ Except d R A J ∧ Except d R B J ∧
      Except d R (link g A B) ∅ := by
  obtain ⟨i,j,hij,hi,hj⟩ := hc
  obtain ⟨a,hA⟩ := ha
  obtain ⟨b,hB⟩ := hb
  have hp : Except d R (link g A B) ∅ := by
    intro l _
    by_cases hl : l = i
    · subst l; exact hab.one sc hj hij
    · exact hab.one sc hi hl
  have aux (r t : Fin k) (hrt : r ≠ t) (hr : ¬Pin d R C r) (ht : ¬Pin d R C t)
      (hra : r ≠ a) : ∃ J : Finset (Fin k), J.card ≤ 2 ∧ Except d R A J ∧ Except d R B J ∧
        Except d R (link g A B) ∅ := by
    have hbb : Except d R B {r,a} := by
      intro l hl; simp at hl
      exact hab.two sc hr hA hra.symm hl.1 hl.2
    have hm : b ∈ ({r,a} : Finset (Fin k)) := by by_contra h'; exact hB (hbb b h')
    refine ⟨{r,a},by simpa using card_insert_le r {a},?_,hbb,hp⟩
    intro l hl; simp at hl hm
    rcases hm with rfl | rfl
    · have he : a = t := by by_contra h'; exact hB (hab.two sc ht hA h' hrt hra)
      subst t; exact hba.two sc ht hB hra hl.2 hl.1
    · exact hba.two sc hr hB hra.symm hl.1 hl.2
  by_cases he : i = a
  · subst a; exact aux j i hij.symm hj hi hij.symm
  · exact aux i j hij hi hj he

theorem Sound.missing (h : Sound F d L v e R) {A : Piece m u} (hn : n ≤ L) (ha : Can n A)
    {J : Finset (Fin k)} (hs : n*v < (k : ℝ) - J.card - e) : ∃ i ∉ J, ¬Pin d R (route F A) i := by
  by_contra! ho
  have hi := h n hn n hn J J A A none ha ha ho ho ho
  linarith

theorem Sound.omitRow (h : Sound F d L v e R) {A : Piece m u} (hn : n ≤ L) (ha : Can n A)
    (hs : n*v < (k : ℝ) - e) : ∃ i, ¬Pin d R (route F A) i := by
  obtain ⟨i,_,hi⟩ := h.missing hn ha (J := ∅) (by simpa using hs)
  exact ⟨i,hi⟩

theorem Sound.cut (h : Sound F d L v e R) (sc : Scale u d δ p q) {l : ℕ}
    {A B : Piece m u} (hn : n ≤ L) (hl : l ≤ L) (ha : Can n A) (hb : Can l B)
    (f : Rule) (hf : Faces R δ (route F (Count.bind f A B)))
    (ht : n*v + l*v < 2*k - 1 - 2*e) (hs : l*v < (k : ℝ) - e) :
    (k : ℝ) - e ≤ n*v := by
  by_contra! hn'
  obtain ⟨i,hi⟩ := h.omitRow hn ha hn'
  obtain ⟨j,hj⟩ := h.omitRow hl hb hs
  change Faces R δ (link f (route F A) (route F B)) at hf
  have hij : j = i := by by_contra he; exact hj (hf.one sc hi he)
  subst j
  have xa : Except d R (route F A) {i} := by
    intro l h'; by_contra hn''
    exact hj (hf.one sc hn'' (Ne.symm (by simpa using h')))
  have xb : Except d R (route F B) {i} := fun l h' => hf.one sc hi (by simpa using h')
  have hh := h n hn l hl {i} ∅ A B (some f) ha hb xa xb (fun r _ => hf.pins sc r)
  simp at hh; linarith

private theorem Sound.side (h : Sound F d L v e R) (sc : Scale u d δ p q)
    (c : Hole m u) (g : Bool) (a b : Tree m u)
    (hf : Faces R δ (route F (Count.bind force (ctx c) (Count.bind (test g) (sub a) (sub b)))))
    (hc : c.leavesCtx + a.leaves + b.leaves ≤ L)
    (ht : c.leavesCtx*v + a.leaves*v + b.leaves*v < 2*k - 1 - 2*e)
    (ha : a.leaves*v < (k : ℝ) - e) : (k : ℝ) - e ≤ c.leavesCtx*v + b.leaves*v := by
  obtain ⟨w,hw,he⟩ := child_cut c g a b
  rw [bind_gate,bind_ctx,← he,← bind_ctx] at hf
  have hh := h.cut sc (by omega : w.leavesCtx ≤ L) (by omega : a.leaves ≤ L)
    (can_ctx w) (can_sub a) force hf (by rw [hw,Nat.cast_add]; linarith) ha
  rw [hw,Nat.cast_add,add_mul] at hh; exact hh

theorem Sound.bound (h : Sound F d L v e R) (sc : Scale u d δ p q)
    (hv : 0 < v) (hv' : v < (k : ℝ) - e) (t : Tree m u) (hl : t.leaves ≤ L)
    (hf : Faces R δ (route F (sub t))) : 2*k - 1 - 2*e ≤ t.leaves*v := by
  by_contra! ht
  have hd : (k : ℝ) - e ≤ t.leaves*v := by
    by_contra! h'
    obtain ⟨i,hi⟩ := h.omitRow hl (can_sub t) h'
    exact hi (hf.pins sc i)
  obtain ⟨c,g,a,b,rfl,hgt,ha,hb⟩ := split_tree t _ _ hv hv' hd
  rw [Context.leaves_plug, Formula.leaves_gate, ← Nat.add_assoc] at hl ht
  push_cast at ht
  simp only [add_mul] at ht hgt
  rw [← bind_ctx, ← bind_gate] at hf
  have hswap := hf
  rw [bind_gate,gate_swap,← bind_gate] at hswap
  have ha' := h.side sc c g a b hf hl ht ha
  have hb' := h.side sc c g b a hswap (by omega) (by linarith) hb
  obtain ⟨i,hi⟩ := h.omitRow (by omega) (can_ctx c) (by linarith)
  obtain ⟨j,hji,hj⟩ := h.missing (by omega) (can_ctx c) (J := {i}) (by simp; linarith)
  obtain ⟨J,hJ,hA,hB,hAB⟩ := common (f := force) (g := test g) (C := route F (ctx c))
    (A := route F (sub a)) (B := route F (sub b)) sc hf hswap
    ⟨i,j,Ne.symm (by simpa using hji),hi,hj⟩ (h.omitRow (by omega) (can_sub a) ha)
    (h.omitRow (by omega) (can_sub b) hb)
  have hh := h _ (by omega) _ (by omega) J ∅ _ _ (some (test g)) (can_sub a) (can_sub b) hA hB hAB
  have hl' : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
  simp only [card_empty,Nat.cast_zero] at hh
  linarith

end
end FormulaComposition.Selector

#print axioms FormulaComposition.Selector.Sound.bound
