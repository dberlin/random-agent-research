module

public import DenseHCUniform
public import DenseHCExpand

@[expose] public section

namespace DenseHC
open Sum
variable {A V S : Type}

/-- Removing any fixed set of constant ones preserves stability. -/
theorem Stable.remove {r : (A → Bool) → V → Prop} (h : Stable r) (keep : V → Prop)
    (fixed : ∀ i, ¬keep i → ∀ y, r y i) : Stable (fun x i => r x i ∧ keep i) := by
  intro x
  obtain ⟨e,he,fe⟩ := h x
  refine ⟨e, ?_, fun i hi => fe i (fun y => (hi y).1)⟩
  intro i
  refine and_congr (he i) ?_
  by_cases eq : e i = i
  · rw [eq]
  · have hi : keep i := Classical.byContradiction fun hn => eq (fe i (fixed i hn))
    have hj : keep (e i) := Classical.byContradiction fun hn =>
      eq (e.injective (fe _ (fixed _ hn)))
    exact iff_of_true hi hj

namespace Switch

variable {G : (A → Bool) → DGraph V} {a b : Bool → V}

theorem uniform (hg : Uniform G) (fixed : ∀ x d, G x (a d) (b d)) :
    Uniform (fun x => graph (G x) a b) := by
  constructor
  · rintro x (i|(_|e))
    · exact fun h => hg.simple x i h.1
    · exact id
    · exact id
  · rintro (i|(_|e)) (j|(_|d))
    · exact (hg.literal i j).withFixed _
    all_goals exact local_const _
  · rintro (i|t)
    · have hr := (hg.row i).remove (fun j => ∀ d, i = a d → j ≠ b d) (by
        intro j hn y
        by_contra hy
        apply hn
        rintro d hi hj
        rw [hi,hj] at hy
        exact hy (fixed y d))
      have hs := hr.sum (stable_const (fun z : Option Bool =>
        graph (G (fun _ => false)) a b (inl i) (inr z)))
      convert hs using 1
      funext x v
      rcases v with j|(_|d) <;> rfl
    · convert stable_const (A := A) (graph (G (fun _ => false)) a b (inr t)) using 1
      funext x v
      cases t <;> rcases v with j|(_|d) <;> rfl
  · rintro (j|t)
    · have hr := (hg.col j).remove (fun i => ∀ d, i = a d → j ≠ b d) (by
        intro i hn y
        by_contra hy
        apply hn
        rintro d hi hj
        rw [hi,hj] at hy
        exact hy (fixed y d))
      have hs := hr.sum (stable_const (fun z : Option Bool =>
        graph (G (fun _ => false)) a b (inr z) (inl j)))
      convert hs using 1
      funext x v
      rcases v with i|(_|d) <;> rfl
    · convert stable_const (A := A) (fun v => graph (G (fun _ => false)) a b v (inr t)) using 1
      funext x v
      cases t <;> rcases v with i|(_|d) <;> rfl

end Switch

/-- Marked arcs have pairwise distinct tails. Heads change to entrance
    proxies after a switch; the labels of the signals never change. -/
structure Marks (S V : Type) where
  src : S ↪ V
  dst : S → V

namespace Marks
open Switch
variable (m : Marks S V) (q : Bool ↪ S)

def fixed (G : (A → Bool) → DGraph V) := ∀ x i, G x (m.src i) (m.dst i)

def hit (f : V → V) (s : S) : Prop := f (m.src s) = m.dst s

noncomputable def proxy : Marks S (Ext V) := by
  classical
  exact ⟨⟨fun i => inl (m.src i),fun _ _ h => m.src.injective (inl.inj h)⟩,
    fun i => if he : ∃ d, q d = i then inr (some (Classical.choose he)) else inl (m.dst i)⟩

theorem inside (d : Bool) : (m.proxy q).dst (q d) = inr (some d) := by
  have he : ∃ e, q e = q d := ⟨d,rfl⟩
  have hh := q.injective (Classical.choose_spec he)
  simp only [proxy,dite_eq_left he,hh]

theorem outside {i : S} (hn : ¬∃ d, q d = i) : (m.proxy q).dst i = inl (m.dst i) := by
  simp only [proxy,dite_eq_right hn]

def add (G : (A → Bool) → DGraph V) (x : A → Bool) := graph (G x) (m.src ∘ q) (m.dst ∘ q)

theorem proxy_fixed {G : (A → Bool) → DGraph V} (h : m.fixed G) : (m.proxy q).fixed (m.add q G) := by
  intro x i
  by_cases he : ∃ d, q d = i
  · obtain ⟨d,rfl⟩ := he
    rw [inside]
    exact Eq.refl _
  · rw [outside m q he]
    exact ⟨h x i,fun d eq => False.elim (he ⟨d,(m.src.injective eq).symm⟩)⟩

theorem proxy_hit {f : V → V} {d : Bool} (hd : ∀ e, m.hit f (q e) ↔ e = d) :
    (m.proxy q).hit (expand (m.src ∘ q) (m.dst ∘ q) d f) = m.hit f := by
  funext i
  apply propext
  unfold hit
  by_cases hi : i = q d
  · subst i
    rw [inside]
    exact iff_of_true (expand_trace _ _ _ _).enter ((hd d).mpr rfl)
  · have hn : m.src i ≠ m.src (q d) := fun h => hi (m.src.injective h)
    have step : expand (m.src ∘ q) (m.dst ∘ q) d f ((m.proxy q).src i) = inl (f (m.src i)) := by
      change expand _ _ _ _ (inl (m.src i)) = _
      simp [expand,hn]
    rw [step]
    by_cases he : ∃ e, q e = i
    · obtain ⟨e,rfl⟩ := he
      rw [inside]
      have hne : ¬m.hit f (q e) := fun h => hi (congrArg q ((hd e).mp h))
      exact iff_of_false (by simp) hne
    · rw [outside m q he]
      exact inl.injEq _ _ |>.to_iff

theorem add_iff [Fintype V] {G : (A → Bool) → DGraph V} (h : m.fixed G)
    (x : A → Bool) (P : (S → Prop) → Prop) :
    (∃ g, Tour (m.add q G x) g ∧ P ((m.proxy q).hit g)) ↔
    ∃ f, Tour (G x) f ∧ (∃ d, ∀ e, m.hit f (q e) ↔ e = d) ∧ P (m.hit f) := by
  constructor
  · rintro ⟨g,hg,hp⟩
    obtain ⟨d,ht⟩ := forced hg
    obtain ⟨hf,hd⟩ := contract_tour (fun e => h x (q e))
      (m.src.injective.comp q.injective) hg ht
    refine ⟨_,hf,⟨d,hd⟩,?_⟩
    change P (m.hit (contract (m.dst ∘ q) d g))
    rw [← m.proxy_hit q (f := contract (m.dst ∘ q) d g) hd, expand_contract ht hg.2]
    exact hp
  · rintro ⟨f,hf,⟨d,hd⟩,hp⟩
    refine ⟨expand (m.src ∘ q) (m.dst ∘ q) d f,expand_tour hf hd,?_⟩
    rw [m.proxy_hit q hd]
    exact hp

end Marks
end DenseHC
