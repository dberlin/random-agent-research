module

public import ArityBounds
public import Theorem12

/-! A tree which probes only above layer zero can be used verbatim on the
original mixed circuit. Its whole list of nonempty leaf domains is preserved,
including branch sequences not followed by any particular address. -/

@[expose] public section
namespace SelectiveLookup.Arity
open Finset Real Filter Thm12
open Thm6 (PTree Probe cube)
open scoped Classical
noncomputable section

variable {b B f : ℕ}

private theorem leaf_layers {X : Type} (T : PTree X) (h : AboveBottom T) :
    ∀ p ∈ T.leaves, ∀ a ∈ p.1, 1 ≤ a.1 := by
  induction T with
  | leaf => simp [PTree.leaves]
  | node l i T U ih iu =>
    obtain ⟨hl,ht,hu⟩ := h
    intro p hp
    simp only [PTree.leaves, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact List.forall_mem_cons.mpr ⟨hl,ih ht p hp⟩
    · exact List.forall_mem_cons.mpr ⟨hl,iu hu p hp⟩

namespace Mixed
variable (C : Mixed b B 5 f)

private theorem valid (T : PTree (Addr b B)) (h : AboveBottom T)
    (ht : TValid C.compile.width T) : TValid C.shape.width T := by
  induction T with
  | leaf => trivial
  | node l i T U ih iu =>
    obtain ⟨hl,ht',hu'⟩ := h
    obtain ⟨hl',hi,ht,hu⟩ := ht
    exact ⟨hl',by simpa only [compile, ite_eq_right (by omega : l ≠ 0)] using hi,
      ih ht' ht,iu hu' hu⟩

private theorem predict (T : PTree (Addr b B)) (h : AboveBottom T) (Y : Word b → Bool)
    (x : Addr b B) : T.pred (fun l i z => C.compile.vals (Y,z) 5 l i) x =
      T.pred (fun l i z => C.vals (Y,z) 5 l i) x := by
  induction T with
  | leaf => rfl
  | node l i T U ih iu =>
    obtain ⟨hl,ht,hu⟩ := h
    rw [PTree.pred, PTree.pred, C.upper_eq (Y,x) (by decide) hl i, ih ht, iu hu]

def path (F : Finset (Fin B × Fin b)) (X : Addr b B) (Y : Word b → Bool) (ps : List Probe) :=
  (cube F X).filter fun x => ∀ p ∈ ps, C.vals (Y,x) 5 p.1 p.2.1 = p.2.2

/-- Every leaf description comes from an actual probe tree on the mixed circuit. -/
def selects (F : Finset (Fin B × Fin b)) (X : Addr b B) (h : ℕ)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool))) (δ : ℝ) (Y : Word b → Bool) : Prop :=
  ∃ T : PTree (Addr b B), AboveBottom T ∧ TValid C.shape.width T ∧ T.depth ≤ h ∧
    (∀ p ∈ T.leaves, (C.path F X Y p.1).Nonempty → (C.path F X Y p.1, p.2) ∈ P) ∧
    (1 / 2 + δ) * (cube F X).card ≤
      (((cube F X).filter fun x =>
        T.pred (fun l i z => C.vals (Y,z) 5 l i) x = C.eval (Y,x)).card : ℝ)

theorem replay (hw : C.shape.WF) {F : Finset (Fin B × Fin b)} {X : Addr b B} {h : ℕ}
    {P : Finset (Finset (Addr b B) × (Addr b B → Bool))} {δ : ℝ} {Y : Word b → Bool}
    (hs : UpperSelects C.compile F X h P δ Y) : C.selects F X h P δ Y := by
  obtain ⟨T,ha,ht,hd,hp,he⟩ := hs
  refine ⟨T,ha,C.valid T ha ht,hd,?_,?_⟩
  · intro p hleaf
    have eq : pathDomain C.compile F X Y p.1 = C.path F X Y p.1 := by
      ext x
      simp only [pathDomain,path,mem_filter]
      refine and_congr_right fun _ => forall_congr' fun a => forall_congr' fun hmem => ?_
      rw [C.upper_eq (Y,x) (by decide) (leaf_layers T ha p hleaf a hmem) _]
    rw [← eq]
    exact hp p hleaf
  · simpa only [C.predict T ha, C.eval_eq hw] using he

end Mixed

/-- The same `1-η/2` exponent is retained: only one quarter of the output
slack is spent absorbing the additive constant from compilation. -/
theorem converse (f : ℕ) (lam Δ η c₀ : ℝ) (hl : 0 < lam) (hd : 0 < Δ) (hη : 0 < η)
    (hη' : η < 1) (hc : 0 < c₀) (q : ℕ) (hq : 2 ≤ q) :
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, lam ≤ A → A ≤ b / (2 * logb 2 b) →
      4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A →
      ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B → ∀ C : Mixed b B 5 f, C.shape.WF → C.shape.GroupOrderLe q →
      C.shape.outputCost ≤ (1-η) * 2^b * log 2 → (C.shape.wires : ℝ) ≤ c * 2^b * numScales lam A →
      ∃ (F : Finset (Fin B × Fin b)) (X : Addr b B)
        (P : Finset (Finset (Addr b B) × (Addr b B → Bool))),
        (2 : ℝ)^b / (b : ℝ)^A ≤ F.card ∧ ProbeOK lam Δ b F.card (mOf lam b F.card / 4) ∧
        (P.card : ℝ) ≤ (2 : ℝ)^((1-η/2) * 2^b) ∧
        ∀ Y, C.selects F X (mOf lam b F.card / 4) P (1/2) Y := by
  obtain ⟨c,hc',n,hn⟩ := price_reserve lam Δ η c₀ hl hd hη hη' hc q hq
  have ht : Tendsto (fun i : ℕ => (2 : ℝ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually
    (eventually_ge_atTop (log (width f) / (η / 4 * log 2))))
  refine ⟨c / 2^f,by positivity,max n m,?_⟩
  intro b hb A ha hu hmin B hB C hw ho hL hW
  have hout : C.compile.outputCost ≤ (1-3*η/4) * 2^b * log 2 := by
    have hlog := (div_le_iff₀ (by positivity : 0 < η / 4 * log 2)).mp (hm b (le_of_max_le_right hb))
    linarith only [C.outputCost,hL,hlog]
  have hp : (C.compile.wires : ℝ) ≤ c * 2^b * numScales lam A := by
    apply price
    convert hW using 1; ring
  obtain ⟨F,X,P,hf,hk,hs,hy⟩ := hn b (le_of_max_le_left hb) A ha hu hmin B hB
    C.compile (C.wf hw) (C.order ho) hout hp
  exact ⟨F,X,P,hf,hk,hs,fun Y => C.replay hw (hy Y)⟩

#print axioms converse
end
end SelectiveLookup.Arity
