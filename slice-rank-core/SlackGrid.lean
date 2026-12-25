module

public import SlackCertificate

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Joint JointKernel Module Finset

variable {n m N q e t : ℕ} {K : Type} [Field K]

section Pencil
local instance : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _

/-- The extra generator fixes all axes, hence never contributes to a pair. -/
private theorem pencil_pairs (hn : 3 ≤ n) (H : System (univ : Finset (Fin n)) (Fin N) K t)
    (T : Table (Fin n) (Fin N) K) (p r : Fin n) (ne : p ≠ r) :
    pairSpan (H.pencil T (on_univ T)) p r = pairSpan H p r := by
  have big : (univ : Finset (Fin n)) ≠ {p,r} := by
    intro eq
    have h := congrArg Finset.card eq
    simp [ne] at h
    omega
  have same (i : Fin t) : pairVector (H.pencil T (on_univ T)) p r i.succ = pairVector H p r i := by
    funext u v
    simp [pairVector,System.pencil]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      have zero : pairVector (H.pencil T (on_univ T)) p r 0 = 0 := by
        funext u v
        simp [pairVector,System.pencil,big]
      rw [zero]
      exact Submodule.zero_mem _
    | succ i => exact Submodule.subset_span ⟨i,(same i).symm⟩
  · rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.succ,same i⟩
end Pencil

private theorem drop_pencil {hnm : n = m+2} {wide : ∀ i : Fin n, width q (n^n) i.val ≤ N}
    {H : System (univ : Finset (Fin n)) (Fin N) K t} {x : Parameters n N → K}
    {T V : Table (Fin n) (Fin N) K} {a : (Bool ⊕ Fin m) ≃ Fin n}
    (hn : 3 ≤ n) (h : Oriented hnm wide (H.pencil T (on_univ T)) x V a) :
    Oriented hnm wide H x V a := by
  refine ⟨h.1,fun z => ?_⟩
  have mem := h.2 z
  rw [pencil_pairs hn H T _ _ (a.injective.ne (by simp))] at mem
  exact mem

private theorem meter_budget (hn : 3 ≤ n) (hnm : n = m+2) (hq : 0 < q) (e : ℕ) :
    Fintype.card (Bool × Equiv.Perm (Fin n) × Meter q n m e) ≤
      2 * slotFactor n * Widths.cost q n e := by
  have cap : Fintype.card (Meter q n m e) ≤ slotFactor n *
      (Widths.boundary q n e + Widths.neither q n + 2 * Widths.one q n e) := by
    simpa only [Meter,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,sq,add_assoc,mul_assoc]
      using readings_le hn hnm hq e
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n.factorial cap)).trans_eq
  unfold Widths.cost
  ring

/-- Simultaneous detection on the numbered grid. Each permutation uses both
orders of its two low axes, so the permitted order may vary with the witness. -/
theorem grid_of_meters (hn : 3 ≤ n) (hnm : n = m+2) (hq : 0 < q)
    (meters : AllMeters n m q e hnm) : GridProbe n q e (2 * slotFactor n * Widths.cost q n e) := by
  intro N _ low wide K _ _ B _ J _ l len G priced T bad
  unfold GridPriced at priced
  choose allowed single prices using priced
  obtain ⟨R,L,C,H,A,base,pure,two,out,mem,formula,ker,ident,spans⟩ :=
    quotient_axes_pairs B hn G len T bad
  let U (j : J) := (C j).act univ
  let D (j : J) (i : Fin n) := if i ∈ allowed j then L j i else 0
  have off (j i) (h : i ∉ allowed j) : D j i = 0 := ite_eq_right h
  have action (j u) : U j (pureTable u) = pureTable (fun i => u i - D j i (R (u i))) := by
    rw [show U j = (C j).act univ from rfl,pure]
    apply congrArg pureTable
    funext i
    by_cases hi : i ∈ allowed j
    · rw [show D j i = L j i from ite_eq_left hi]
    rw [off j i hi,LinearMap.zero_apply,sub_zero]
    exact DFunLike.congr_fun ((formula j i).symm.trans (ident j i (single j i hi))) (u i)
  let V (j : J) := U j (T j)
  let F (j : J) := (H j).pencil (V j) (on_univ (V j))
  have fixed (j : J) : ∀ i, ((F j).D i).card + 2 ≤ n := pencil_fixed (by omega) (two j) (V j)
  have charge (j : J) (p r : Fin n) (ne : p ≠ r) :
      let W := pairSpan (F j) p r
      finrank K W ≤ q ∧
      (p ∈ allowed j → r ∈ allowed j → HasTests W (Widths.root q e) (Widths.root q e)) ∧
      (p ∈ allowed j → HasTests W 0 (Widths.columns q e)) := by
    unfold F
    rw [pencil_pairs hn _ _ p r ne,spans j p r ne]
    exact prices j p r ne _ _ (ker j p) (ker j r)
  obtain ⟨x,ground,inj,detect⟩ := common_quotient (r := fun j => l j + 1) B (by omega : 2 ≤ n)
    hq (pow_pos (by omega : 0 < n) n) le_rfl F len fixed
  have useMeters := meters N low wide K B J (fun j => l j + 1) F len fixed allowed charge
    R D U base off action x ground
  let order (b : Bool) (σ : Equiv.Perm (Fin n)) := if b then
    (Equiv.sumCongr (Equiv.swap false true) (Equiv.refl _)).trans (orient hnm σ) else orient hnm σ
  have slot (b : Bool) (σ : Equiv.Perm (Fin n)) (i : Fin m) :
      (σ (order b σ (.inr i))).val = i.val + 2 := by
    cases b <;> exact orient_slot hnm σ i
  choose P inside read using fun b σ => useMeters (order b σ) σ (slot b σ)
  let Z := Bool × Equiv.Perm (Fin n) × Meter q n m e
  let Q : Table (Fin n) (Fin N) K →ₗ[K] (Z → K) :=
    LinearMap.pi fun z => (LinearMap.proj z.2.2).comp (P z.1 z.2.1)
  refine ⟨Z,inferInstance,Q,meter_budget hn hnm hq e,?_,
    fun v hv z => inside z.1 z.2.1 v hv z.2.2⟩
  rintro j ⟨v,hv,eq⟩
  let W := T j - v
  have zero (b σ) : P b σ W = 0 := by
    have h : Q W = 0 := by rw [show W = T j - v from rfl,map_sub,eq,sub_self]
    exact funext fun i => congrFun h (b,σ,i)
  have pencil : U j W ∈ (F j).space := by
    rw [show W = T j - v from rfl,map_sub]
    exact (H j).pencil_mem (V j) (on_univ _) _ (mem j v hv)
  have fail : U j W ∉ (H j).space := by
    rw [show W = T j - v from rfl,map_sub]
    exact fun h => out j (((H j).space.sub_mem_iff_left (mem j v hv)).mp h)
  have sub : (H j).space ≤ (F j).space := by
    rw [show F j = (H j).pencil (V j) (on_univ _) from rfl,pencil_space]
    exact le_sup_left
  obtain ⟨f,kill,one,support,_⟩ := detect j _ sub (pencil_proper (H j) (V j)) _ pencil fail
  apply one_ne_zero (α := K)
  rw [← one]
  apply glue_oriented hn hnm hq wide (H j) (two j) x (U j W) f inj kill support
  intro σ
  apply drop_pencil (T := V j) hn
  by_cases h : orient hnm σ (.inl true) ∈ allowed j → orient hnm σ (.inl false) ∈ allowed j
  · exact read false σ j h W pencil (zero false σ)
  · exact Oriented.unswap (read true σ j (fun left => (h (fun _ => left)).elim) W pencil (zero true σ))

#check grid_of_meters
#print axioms grid_of_meters
end SliceCore.Block.Rectangular.Slack
