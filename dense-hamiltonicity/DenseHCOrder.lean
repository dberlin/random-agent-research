module

public import DenseHCPad
public import DenseHCUniform
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace DenseHC.Pad
open Sum
variable {A V W : Type} {G : (A → Bool) → DGraph V}

private theorem erase {r : (A → Bool) → V → Prop} (h : Stable r) (p : V → Prop)
    (fixed : ∀ j, p j → ∀ x, r x j) : Stable (fun x j => r x j ∧ ¬p j) := by
  intro x
  obtain ⟨e,he,fe⟩ := h x
  refine ⟨e,?_,fun j hj => fe j (fun y => (hj y).1)⟩
  intro j
  have hp : p j ↔ p (e j) := by
    constructor
    · intro h₁
      rwa [fe j (fixed j h₁)]
    · intro h₁
      have eq := e.injective (fe (e j) (fixed _ h₁))
      rwa [eq] at h₁
  exact and_congr (he j) (not_congr hp)

private theorem parts {r : (A → Bool) → Added V → Prop}
    (hl : Stable (fun x s => r x (inl s))) (hr : Stable (fun x t => r x (inr t))) : Stable r := by
  have eq : r = fun x => Sum.elim (fun s => r x (inl s)) (fun t => r x (inr t)) := by
    funext x i
    cases i <;> rfl
  rw [eq]
  exact hl.sum hr

theorem uniform (hg : Uniform G) (a b : V) (ab : ∀ x, G x a b) (ba : ∀ x, G x b a) :
    Uniform (fun x => subdivide (G x) a b) := by
  have hh : ∀ i j, link a b i j → ∀ x, G x i j := by
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ab
    · exact ba
  constructor
  · rintro x (i|i)
    · exact fun h => hg.simple x i h.1
    · exact id
  · rintro (i|i) (j|j)
    · exact (hg.literal i j).withFixed _
    · exact local_const _
    · exact local_const _
    · exact local_const False
  · rintro (i|i)
    · exact parts (erase (hg.row i) (link a b i) (hh i)) (stable_const (fun _ => i = a ∨ i = b))
    · exact parts (stable_const (fun j => j = a ∨ j = b)) (stable_const (fun _ => False))
  · rintro (j|j)
    · exact parts (erase (hg.col j) (fun i => link a b i j) (fun i => hh i j))
        (stable_const (fun _ => j = a ∨ j = b))
    · exact parts (stable_const (fun i => i = a ∨ i = b)) (stable_const (fun _ => False))

private theorem stable_reindex {r : (A → Bool) → V → Prop} (h : Stable r) (e : W ≃ V) :
    Stable (fun x j => r x (e j)) := by
  intro x
  obtain ⟨p,hp,fp⟩ := h x
  refine ⟨(e.trans p).trans e.symm,?_,?_⟩
  · intro j
    change r x (e j) ↔ r (fun _ => false) (e (e.symm (p (e j))))
    rw [e.apply_symm_apply]
    exact hp _
  · intro j hj
    change e.symm (p (e j)) = j
    rw [fp _ hj,e.symm_apply_apply]

theorem reindex (hg : Uniform G) (e : W ≃ V) :
    Uniform (fun x i j => G x (e i) (e j)) :=
  ⟨fun x i => hg.simple x (e i), fun i j => hg.literal (e i) (e j),
    fun i => stable_reindex (hg.row (e i)) e, fun j => stable_reindex (hg.col (e j)) e⟩

private theorem move {H : DGraph V} (e : W ≃ V) (h : Hamiltonian H) :
    Hamiltonian (fun i j => H (e i) (e j)) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => e.symm (f (e i)),?_,?_⟩
  · intro i
    rw [e.apply_symm_apply]
    exact hf.1 _
  · intro P hs i hi j
    have step (v : V) (hv : P (e.symm v)) : P (e.symm (f v)) := by
      simpa only [e.apply_symm_apply] using hs _ hv
    simpa only [Function.comp_apply,e.symm_apply_apply] using hf.2 (P ∘ e.symm) step (e i)
      (by simpa only [Function.comp_apply,e.symm_apply_apply] using hi) (e j)

theorem reindex_iff (H : DGraph V) (e : W ≃ V) :
    Hamiltonian (fun i j => H (e i) (e j)) ↔ Hamiltonian H := by
  constructor
  · intro h
    simpa only [e.apply_symm_apply] using move e.symm h
  · exact move e

theorem any_order [Fintype V] (hg : Uniform G) (sy : ∀ x i j, G x i j → G x j i)
    (a b c : V) (ca : c ≠ a) (cb : c ≠ b) (ab : ∀ x, G x a b)
    (av : ∀ x, Available (G x) a b) (n : ℕ) (hn : Fintype.card V ≤ n) :
    ∃ J : (A → Bool) → DGraph (Fin n), Uniform J ∧ (∀ x i j, J x i j → J x j i) ∧
      ∀ x, Hamiltonian (J x) ↔ Hamiltonian (G x) := by
  suffices aux : ∀ d : ℕ, Fintype.card V + d = n →
      ∃ J : (A → Bool) → DGraph (Fin n), Uniform J ∧ (∀ x i j, J x i j → J x j i) ∧
        ∀ x, Hamiltonian (J x) ↔ Hamiltonian (G x) from aux (n - Fintype.card V) (by omega)
  clear hn
  intro d
  induction d generalizing V with
  | zero =>
    intro h
    let e : Fin n ≃ V := (Fintype.equivFinOfCardEq (by simpa using h : Fintype.card V = n)).symm
    exact ⟨_,reindex hg e,fun x i j => sy x (e i) (e j),fun x => reindex_iff _ e⟩
  | succ d ih =>
    intro h
    have ba := fun x => sy x a b (ab x)
    have ne : a ≠ b := by
      intro eq
      exact hg.simple (fun _ => false) a (eq.symm ▸ ab (fun _ => false))
    let H := fun x => subdivide (G x) a b
    have law : ∀ x, Hamiltonian (H x) ↔ Hamiltonian (G x) :=
      fun x => ⟨contract (ab x) (ba x) ne,fun hx => by
        obtain ⟨f,hf,_⟩ := insert (av x) c ca cb hx
        exact ⟨f,hf⟩⟩
    have more : ∀ x, Available (H x) (inl a) tip :=
      fun x hx => insert (av x) c ca cb ((law x).mp hx)
    have sz : Fintype.card (Added V) + d = n := by
      rw [Fintype.card_sum,Fintype.card_unit]
      omega
    obtain ⟨J,hj,sj,ej⟩ := ih (uniform hg a b ab ba) (fun x => symm (sy x)) (inl a) tip
      (inl c) (fun e => ca (inl.inj e)) (by simp) (fun _ => Or.inl rfl) more sz
    exact ⟨J,hj,sj,fun x => (ej x).trans (law x)⟩

end DenseHC.Pad
