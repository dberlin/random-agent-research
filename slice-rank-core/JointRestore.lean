module

public import JointRestoreRead

@[expose] public section
noncomputable section
namespace SliceCore.Block

/-- The linear map may mix coordinates of different axes. Only the image of
actual representations, not arbitrary multipliers after restriction, matters. -/
def Probes {I F : Type} [Field F] (A : Finset I) (V : Type) (B : Subfield F) (t b : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (G : J → System A V F t) (T : J → Table I V F),
    (∀ j, On A (T j)) → (∀ j, T j ∉ (G j).space) →
    ∃ (D : Type) (_ : Fintype D) (P : Table I V F →ₗ[F] (D → F)), Fintype.card D ≤ b ∧
      (∀ j, P (T j) ∉ (G j).space.map P) ∧
      ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ i, P U i ∈ B

namespace Joint
open Classical Finset

variable {I V F J : Type} [Field F] {A : Finset I} {m n t q : ℕ}

private def pack (e : Fin m ≃ ↥A) (d : Fin n ≃ V) (x : I → V) : Positions m n :=
  fun a => d.symm (x (e a).val)

private def unpack (e : Fin m ≃ ↥A) (d : Fin n ≃ V) (o : Fin m) (z : Positions m n) (i : I) :=
  if h : i ∈ A then d (z (e.symm ⟨i,h⟩)) else d (z o)

private theorem pack_agree (e : Fin m ≃ ↥A) (d : Fin n ≃ V) (o : Fin m) (x : I → V)
    (i : I) (hi : i ∈ A) : x i = unpack e d o (pack e d x) i := by
  simp [pack,unpack,hi]

/-- Relabeling the active axes is faithful on the entire generated space:
read multipliers forward and pull them back along the inverse map. -/
private theorem indexed_system (e : Fin m ≃ ↥A) (d : Fin n ≃ V) (o : Fin m)
    (G : System A V F t) :
    ∃ H : System (univ : Finset (Fin m)) (Fin n) F t,
      ∀ T, On A T → ((LinearMap.funLeft F F (unpack e d o)) T ∈ H.space ↔ T ∈ G.space) := by
  let _ : DecidableEq (Fin m) := fun _ _ => Classical.propDecidable _
  let D j := univ.filter (fun a => (e a).val ∈ G.D j)
  let R := LinearMap.funLeft F F (unpack e d o)
  have dep (j) : ∀ x y : Positions m n, (∀ a, a ∉ D j → x a = y a) →
      R (G.g j) x = R (G.g j) y := by
    intro x y h
    apply G.depends j
    intro i hi
    obtain ⟨ha,hd⟩ := mem_sdiff.mp hi
    have no : e.symm ⟨i,ha⟩ ∉ D j := by simp [D,hd]
    simp only [unpack,dite_eq_left ha,h _ no]
  let H : System (univ : Finset (Fin m)) (Fin n) F t := {
    D := D
    sub := fun _ => subset_univ _
    g := fun j => R (G.g j)
    depends := fun j x y h => dep j x y fun a ha => h a (mem_sdiff.mpr ⟨mem_univ _,ha⟩) }
  refine ⟨H,fun T hT => ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨u,hu,eq⟩ := (H.mem _).mp mem
    refine (G.mem T).mpr ⟨fun j x => u j (pack e d x),fun j x y h => ?_,?_⟩
    · apply hu j
      intro a ha
      exact congrArg d.symm (h _ (mem_filter.mp ha).2)
    · funext x
      have eq' := congrFun eq (pack e d x)
      change T (unpack e d o (pack e d x)) = _ at eq'
      rw [← hT x _ (pack_agree e d o x),Finset.sum_apply] at eq'
      rw [eq',Finset.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      exact congrArg (· * u j (pack e d x))
        (G.depends j x _ fun i hi => pack_agree e d o x i (sdiff_subset hi)).symm
  · intro mem
    obtain ⟨u,hu,rfl⟩ := (G.mem _).mp mem
    refine (H.mem _).mpr ⟨fun j => R (u j),fun j x y h => ?_,?_⟩
    · apply hu j
      intro i hi
      have ha := G.sub j hi
      have hd : e.symm ⟨i,ha⟩ ∈ D j := by simp [D,hi]
      simp only [unpack,dite_eq_left ha,h _ hd]
    · rw [map_sum]
      exact sum_congr rfl fun _ _ => rfl

variable [Fintype V]

/-- Theorem 23, simultaneous detection before row transfer. The same map
works for all the membership questions, with varying numbers of generators,
and sends subfield-valued input tables to subfield-valued outputs. -/
theorem restored_family [Finite J] {r : J → ℕ} (B : Subfield F) [Infinite B]
    (hm : 2 ≤ A.card) (hq : 0 < q) (G : ∀ j, System A V F (r j))
    (size : ∀ j, r j < q) (T : J → Table I V F) (dep : ∀ j, On A (T j)) :
    ∃ (D : Type) (_ : Fintype D) (P : Table I V F →ₗ[F] (D → F)),
      Fintype.card D = restoredCost q A.card ∧
      Fintype.card D ^ 2 ≤ A.card.factorial ^ 2 *
        (8 * (A.card^A.card)^2 * q) ^ twicePower A.card ∧
      (∀ j, P (T j) ∈ (G j).space.map P ↔ T j ∈ (G j).space) ∧
      ∀ v : Table I V F, (∀ z, v z ∈ B) → ∀ i, P v i ∈ B := by
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let d := (Fintype.equivFin V).symm
  let o : Fin A.card := ⟨0,by omega⟩
  let R := LinearMap.funLeft F F (unpack e d o)
  choose H mem using fun j => indexed_system e d o (G j)
  obtain ⟨D,inst,P,card,detect,base⟩ := restored_grid B hm hq H size (fun j => R (T j))
  refine ⟨D,inst,P.comp R,card,card.symm ▸ restoredCost_sharp hq hm,?_,
    fun v hv i => base (R v) (fun _ => hv _) i⟩
  intro j
  refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
  rintro ⟨v,hv,eq⟩
  exact (mem j _ (dep j)).mp ((detect j).mp
    ⟨R v,(mem j v ((G j).on_space hv)).mpr hv,eq⟩)

/-- Interface used by the one-axis counting argument. -/
theorem restored_probe (A : Finset I) (hm : 2 ≤ A.card) (t : ℕ) (B : Subfield F) [Infinite B] :
    Probes A V B t (restoredCost (t+1) A.card) := by
  intro J _ G T dep bad
  obtain ⟨D,inst,P,card,_,detect,base⟩ := restored_family B hm (Nat.succ_pos t) G
    (fun _ => Nat.lt_succ_self t) T dep
  exact ⟨D,inst,P,card.le,fun j h => bad j ((detect j).mp h),base⟩

#check restored_family
#print axioms restored_family
#check restored_probe
#print axioms restored_probe
end Joint
end SliceCore.Block
