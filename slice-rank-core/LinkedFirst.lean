module
public import LinkedFirstSystem
public import LinkedNextGuard
public import RigidForceLift
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.Linked
open Classical Finset PrimaryBuild

section Pinned
variable {I J P K F : Type} {X : I → Type} {a b c o : I} {n : ℕ} [Fintype I] [Fintype K] [Field F]

/-- Individual inclusion, not merely a bound on the cardinality of the output. -/
theorem Guard.pinned (G : Guard X a b c o n) (e : X o ≃ J × (P ⊕ G.Mark))
    (R : P → (∀ i, X i) → F) {cuts : K → Cut I} (dep : ∀ r, Dep (univ.erase o) (R r))
    (early : ∀ k, o ∉ (cuts k).fixed) {S : ∀ i, Finset (X i)}
    (full : ∀ i, i ≠ o → ∀ w, w ∈ S i) (j : J) (r : P) (ext : Extends S (G.data e R j) (patterns cuts))
    {g} (dg : Fixed cuts g) (other : ∀ p, p ≠ r → Gen cuts g (R p))
    (marks : ∀ p l, Gen cuts g (point (univ.erase o) F (G.mark p l))) (no : ¬ Gen cuts g (R r)) :
    e.symm (j,.inl r) ∈ S o := by
  by_contra miss
  obtain ⟨u,du,eq⟩ := G.on_rows e R (g := g) early j (S o) (by
    rintro (p | ⟨p,l⟩) hp
    · exact other p (fun h => miss (by subst p; exact hp))
    · exact marks p l)
  obtain ⟨g',v,_,dv,rep,pin,_⟩ := ext.pair dg du (fun x hx => eq x (hx o))
  let ins (x : ∀ i, X i) := Function.update x o (e.symm (j,.inl r))
  apply no
  refine ⟨fun k x => v k (ins x),fun k x y h => dv k _ _ ?_,?_⟩
  · intro i hi
    by_cases io : i = o
    · subst i; simp [ins]
    · simp [ins,io,h i hi]
  · funext x
    have h : G.data e R j (ins x) = R r x := by
      simp only [Guard.data,ins,Function.update_self,Equiv.apply_symm_apply,ite_true,Guard.row,Sum.elim_inl]
      exact dep _ _ _ fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
    rw [← h,rep]
    refine sum_congr rfl fun k _ => ?_
    have diff (i) (hi : i ∈ (cuts k).fixed) : i ≠ o := fun h => early k (h ▸ hi)
    rw [pin k (ins x) (fun i hi => full i (diff i hi) _),
      dg k (ins x) x (fun i hi => Function.update_of_ne (diff i hi) _ _)]

omit [Fintype I] in
theorem on_box {S : ∀ i, Finset (X i)} {T : (∀ i, X i) → F} {p : Fin n → Pattern I}
    (h : ¬ Extends S T p) : ∃ f, Rectangular.LocalFactors p f ∧
      ∀ x, (∀ i, x i ∈ S i) → T x = ∑ j, ∏ B ∈ (p j).parts, f j B x := by
  by_contra no
  exact h (fun f dep eq => (no ⟨f,dep,eq⟩).elim)
end Pinned

namespace First
variable {F : Type} [Field F] {k s : ℕ}

abbrev Input (k s : ℕ) := Space k (Out k s)
abbrev Width (k : ℕ) := (t k+k)^2 * (t k*k+1) * (t k*t k+1)
abbrev FirstList (k s : ℕ) := Guard.Slot (Input k s) x y 1

theorem dimensions (k s : ℕ) : Fintype.card Axis = 5 ∧
    Fintype.card (Input k s x) = t k+k+2+(t k+1) ∧
    Fintype.card (Input k s y) = t k+k+(t k+1)+(t k+1) ∧
    Fintype.card (Input k s c) = t k*k+1+t k ∧ Fintype.card (Input k s d) = t k*t k+1 ∧
    Fintype.card (P k) = Width k := by
  change Fintype.card Axis = 5 ∧ Fintype.card (X k) = _ ∧ Fintype.card (Y k) = _ ∧
    Fintype.card (C k) = _ ∧ Fintype.card (Last k) = _ ∧ _
  simp [Axis,X,Y,C,C₀,Last,B,V₀,P,Width,sq,mul_assoc,add_assoc]

theorem budget (s : ℕ) (hk : 2 ≤ k) :
    Fintype.card (FirstList k s) = 5*t k+2*k+3 ∧ Fintype.card (Slots k) = 10*t k+6 ∧
    Fintype.card (FirstList k s) < 12*t k+8 ∧ Fintype.card (Slots k) < 12*t k+8 := by
  have bound : k ≤ t k := Nat.le_mul_of_pos_left _ (by omega)
  have len : Fintype.card (FirstList k s) = 5*t k+2*k+3 := by
    change Fintype.card ((Fin (Fintype.card (X k) - 1) ⊕ Fin (Fintype.card (Y k) - 1)) ⊕ Fin 0) = _
    simp only [X,Y,B,V₀,Fintype.card_sum,Fintype.card_fin]
    omega
  rw [len,(costs hk).2]
  omega

def Result (F : Type) [Field F] (k s : ℕ) : Prop :=
  ∃ (T : Fin s → (∀ i, Input k s i) → F)
    (p : Fin (Fintype.card (FirstList k s)) → Pattern Axis)
    (q : Fin (Fintype.card (Slots k)) → Pattern Axis),
    (∀ l, (p l).parts.card = 2) ∧ (∀ l, (q l).parts.card = 2) ∧
    (∀ j, ¬ Rectangular.Realizes (T j) p) ∧ (∀ j, Rectangular.Realizes (T j) q) ∧
    (∀ j (S : ∀ i, Finset (Input k s i)) i, i ≠ o → ∀ w, w ∉ S i → ∃ f, Rectangular.LocalFactors p f ∧
      ∀ z, (∀ a, z a ∈ S a) → T j z = ∑ l, ∏ B ∈ (p l).parts, f l B z) ∧
    ∀ S : ∀ i, Finset (Input k s i), (∀ j, Extends S (T j) p) → (∀ j, Extends S (T j) q) →
      (∀ i, i ≠ o → ∀ w, w ∈ S i) ∧ (∀ j : Fin s, ∀ r : P k, (j,Sum.inl r) ∈ S o) ∧
      s * Width k ≤ (S o).card

/-- Theorem 14 at every k ≥ 2. The first list detects every input deletion;
the second list is feasible, but extension of supplied factors pins each
primary output separately on each disjoint copy. -/
theorem construction (F : Type) [Field F] (hk : 2 ≤ k) (hs : 0 < s) : Result F k s := by
  let : NeZero (t k+k) := ⟨by omega⟩
  let : NeZero s := ⟨hs.ne'⟩
  let j₀ := Classical.arbitrary (Out k s)
  obtain ⟨u,v,hu,hv⟩ := labels hk
  let L : Lab k := ⟨u,v,hu,hv⟩
  let G := L.guard j₀
  let e : Input k s o ≃ Fin s × (P k ⊕ G.Mark) := Equiv.refl _
  obtain ⟨cuts,R,early,dep,rich',supp,sys⟩ := system F hk L j₀
  have dr : ∀ r, Dep (univ.erase o) (R r) := dep
  have richG : G.Rich R := rich'
  let T := G.data e R
  have all (j : Fin s) {S : ∀ i, Finset (Input k s i)} (ext : Extends S (T j) (patterns G.first)) :=
    G.inputs e R (fun p u v h => dr p u v (fun i hi => h i (by simpa only [mem_erase,mem_univ] using hi)))
      richG supp j ext
  refine ⟨T,patterns G.first,patterns cuts,fun _ => Cut.two _,fun _ => Cut.two _,?_,?_,?_,?_⟩
  · exact fun j => G.guard_impossible e R
      (fun p u v h => dr p u v (fun i hi => h i (by simpa only [mem_erase,mem_univ] using hi))) richG j
  · intro j
    obtain ⟨_,h,_,_,_,_,_,_,_,_,fixed,rep,marks,_⟩ := sys (Classical.arbitrary _)
    refine G.realizes e R (g := h) early fixed rep (fun p l => ?_) j
    convert marks p l using 2
    · ext i; simp only [mem_erase]
    · rfl
  · intro j S i hi w miss
    apply on_box
    exact fun h => miss (all j h i hi w)
  · intro S first second
    have full := all ⟨0,hs⟩ (first _)
    have pin (j : Fin s) (r : P k) : e.symm (j,.inl r) ∈ S o := by
      obtain ⟨g,_,_,dg,other,marks,no,_⟩ := sys r
      refine G.pinned e R (fun p u v h => dr p u v (fun i hi => h i
        (by simpa only [mem_erase,mem_univ] using hi))) early full j r (second j) dg other ?_ no
      intro p l
      convert marks p l using 2
      · ext i; simp only [mem_erase]
      · rfl
    refine ⟨full,pin,?_⟩
    have card := (dimensions k s).2.2.2.2.2
    rw [show s * Width k = Fintype.card (Fin s × P k) by simp [card],← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun z : Fin s × P k => (⟨e.symm (z.1,.inl z.2),pin _ _⟩ : S o))
    intro z w h
    have eq := Prod.mk.inj (e.symm.injective (congrArg Subtype.val h :
      e.symm (z.1,.inl z.2) = e.symm (w.1,.inl w.2)))
    exact Prod.ext eq.1 (Sum.inl.inj eq.2)

#check dimensions
#print axioms dimensions
#check budget
#print axioms budget
#check construction
#print axioms construction
end First
end SliceCore.Block.Joint.TwoList.Linked
