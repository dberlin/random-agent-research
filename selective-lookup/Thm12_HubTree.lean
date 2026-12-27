module

public import Theorem12Statement
public import CubeBound

/-! # Exact probe trees for the counted hub fibers

Leaf predictions are masked off their domains. This is important: counting
unmasked output functions instead would not give the required list bound. -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset Thm6 CubeBound
open scoped Classical
noncomputable section
variable {b B : ℕ} (C : Circuit b B 5) (Y : Word b → Bool)

/-- Every probe in either subtree, including unreachable ones, reads above
the bottom layer. `TValid` separately checks both upper index bounds. -/
def AboveBottom {X : Type} : PTree X → Prop
  | .leaf _ => True
  | .node l _ t₀ t₁ => 1 ≤ l ∧ AboveBottom t₀ ∧ AboveBottom t₁

/-- A witness to `Selects` whose tree only probes upper gates. -/
def UpperSelects (C : Circuit b B 5) (free : Finset (Fin B × Fin b)) (pin : Addr b B) (h : ℕ)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool))) (δ : ℝ) (Y : Word b → Bool) : Prop :=
  ∃ T : PTree (Addr b B), AboveBottom T ∧ TValid C.width T ∧ T.depth ≤ h ∧
    (∀ p ∈ T.leaves, (pathDomain C free pin Y p.1).Nonempty →
      (pathDomain C free pin Y p.1, p.2) ∈ P) ∧
    (1 / 2 + δ) * (cube free pin).card ≤
      (((cube free pin).filter fun x =>
        T.pred (fun l i x => C.vals (Y, x) 5 l i) x = C.eval (Y, x)).card : ℝ)

lemma UpperSelects.selects {C : Circuit b B 5} {free : Finset (Fin B × Fin b)} {pin : Addr b B}
    {h : ℕ} {P : Finset (Finset (Addr b B) × (Addr b B → Bool))} {δ : ℝ} {Y : Word b → Bool}
    (hs : UpperSelects C free pin h P δ Y) : Selects C free pin h P δ Y := by
  obtain ⟨T,-,hT⟩ := hs
  exact ⟨T,hT⟩

private def readGate (g : Σ _ : ℕ, ℕ) (x : Addr b B) := C.vals (Y,x) 5 g.1 g.2

private lemma tree_on (L : List (Σ _ : ℕ, ℕ)) (D : Finset (Addr b B))
    (hL : ∀ g ∈ L, 1 ≤ g.1 ∧ g.1 < 4 ∧ g.2 < C.width g.1) :
    ∃ T : PTree (Addr b B), AboveBottom T ∧ TValid C.width T ∧ T.depth ≤ L.length ∧
      (∀ x ∈ D, T.pred (fun l i z => C.vals (Y,z) 5 l i) x = C.eval (Y,x)) ∧
      ∀ p ∈ T.leaves, let F := D.filter fun x => ∀ a ∈ p.1, C.vals (Y,x) 5 a.1 a.2.1 = a.2.2
                     p.2 = (fun z => decide (z ∈ F) && C.eval (Y,z)) ∧
                     ∀ x ∈ F, F = D.filter (fun z => ∀ g ∈ L, readGate C Y g z = readGate C Y g x) := by
  induction L generalizing D with
  | nil =>
    refine ⟨.leaf (fun z => decide (z ∈ D) && C.eval (Y,z)), trivial, trivial, le_rfl, ?_, ?_⟩
    · intro x hx; simp [PTree.pred,hx]
    · intro p hp; simp only [PTree.leaves,List.mem_singleton] at hp; subst p; simp
  | cons g L ih =>
    let Dv := fun v : Bool => D.filter fun x => readGate C Y g x = v
    have ih' := fun v => ih (Dv v) (fun a ha => hL a (List.mem_cons_of_mem _ ha))
    obtain ⟨T₀,u₀,h₀,d₀,p₀,f₀⟩ := ih' false
    obtain ⟨T₁,u₁,h₁,d₁,p₁,f₁⟩ := ih' true
    obtain ⟨hgu,hgl,hgi⟩ := hL g (List.mem_cons_self ..)
    refine ⟨.node g.1 g.2 T₀ T₁, ⟨hgu,u₀,u₁⟩, ⟨hgl,hgi,h₀,h₁⟩, ?_, ?_, ?_⟩
    · rw [PTree.depth,List.length_cons]; exact Nat.add_le_add_right (max_le d₀ d₁) _
    · intro x hx
      rw [PTree.pred]
      cases h : C.vals (Y,x) 5 g.1 g.2
      · exact p₀ x (mem_filter.mpr ⟨hx,h⟩)
      · exact p₁ x (mem_filter.mpr ⟨hx,h⟩)
    intro p hp
    have aux (v : Bool) (p : List Probe × (Addr b B → Bool))
        (hf : let F := (Dv v).filter fun x => ∀ a ∈ p.1, C.vals (Y,x) 5 a.1 a.2.1 = a.2.2
              p.2 = (fun z => decide (z ∈ F) && C.eval (Y,z)) ∧
              ∀ x ∈ F, F = (Dv v).filter (fun z => ∀ a ∈ L, readGate C Y a z = readGate C Y a x)) :
        let F := D.filter fun x => ∀ a ∈ (g.1,g.2,v) :: p.1, C.vals (Y,x) 5 a.1 a.2.1 = a.2.2
        p.2 = (fun z => decide (z ∈ F) && C.eval (Y,z)) ∧
        ∀ x ∈ F, F = D.filter (fun z => ∀ a ∈ g :: L, readGate C Y a z = readGate C Y a x) := by
      have he : (D.filter fun x => ∀ a ∈ (g.1,g.2,v) :: p.1, C.vals (Y,x) 5 a.1 a.2.1 = a.2.2) =
          ((Dv v).filter fun x => ∀ a ∈ p.1, C.vals (Y,x) 5 a.1 a.2.1 = a.2.2) := by
        ext x
        rw [mem_filter,mem_filter,show Dv v = D.filter (fun z => readGate C Y g z = v) from rfl,
          mem_filter]
        simp only [List.forall_mem_cons,readGate,and_assoc]
      dsimp only
      rw [he]
      refine ⟨hf.1,fun x hx => ?_⟩
      have hxv : readGate C Y g x = v := (mem_filter.mp (mem_filter.mp hx).1).2
      exact (hf.2 x hx).trans (by ext z; simp [Dv,hxv,and_assoc])
    simp only [PTree.leaves,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact aux false a (f₀ a ha)
    · exact aux true a (f₁ a ha)

lemma cube_eq (F : Finset (Fin B × Fin b)) (X : Addr b B) : cube F X = cubeOf F X := by
  ext z; simp [cube,cubeOf,SameOff,Prod.forall]

lemma selects_hubs (Hub : ℕ → Finset ℕ) (F : Finset (Fin B × Fin b)) (X : Addr b B)
    (P : Finset (Finset (Addr b B) × (Addr b B → Bool)))
    (hP : ∀ x ∈ cubeOf F X, (fiber C Hub (cubeOf F X) Y x,
      fun z => decide (z ∈ fiber C Hub (cubeOf F X) Y x) && C.eval (Y,z)) ∈ P)
    (h : ℕ) (hh : hubTotal C Hub ≤ h) : UpperSelects C F X h P (1/2) Y := by
  have hv (g : Σ _ : ℕ, ℕ) (hg : g ∈ (hubIx C Hub).toList) :
      1 ≤ g.1 ∧ g.1 < 4 ∧ g.2 < C.width g.1 := by
    obtain ⟨hg',hi⟩ := mem_sigma.mp (mem_toList.mp hg)
    exact ⟨(mem_Ico.mp hg').1,(mem_Ico.mp hg').2,(mem_filter.mp hi).2⟩
  obtain ⟨T,hu,ht,hd,hpred,hf⟩ := tree_on C Y _ (cubeOf F X) hv
  rw [length_toList,card_hubIx] at hd
  refine ⟨T,hu,ht,hd.trans hh,?_,?_⟩
  · intro p hp hne
    obtain ⟨x,hx⟩ := hne
    unfold pathDomain at hx ⊢
    rw [cube_eq] at hx ⊢
    obtain ⟨he,hb'⟩ := hf p hp
    have hdom := hb' x hx
    have hfib : ((cubeOf F X).filter fun z => ∀ g ∈ (hubIx C Hub).toList,
        readGate C Y g z = readGate C Y g x) = fiber C Hub (cubeOf F X) Y x := by
      ext z
      simp only [fiber,mem_filter,mem_toList]
      refine and_congr_right fun _ => ⟨?_,?_⟩
      · intro hz j hj i hi hw
        exact hz ⟨j,i⟩ (mem_sigma.mpr ⟨hj,mem_filter.mpr ⟨hi,hw⟩⟩)
      · intro hz g hg
        obtain ⟨hj,hi⟩ := mem_sigma.mp hg
        exact hz g.1 hj g.2 (mem_filter.mp hi).1 (mem_filter.mp hi).2
    rw [he,hdom,hfib]
    exact hP x (mem_filter.mp hx).1
  · rw [cube_eq,filter_true_of_mem (fun x hx => hpred x hx)]
    norm_num

end
end SelectiveLookup.Thm12
