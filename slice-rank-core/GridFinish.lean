module

public import GridFinishWidths

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.GridTest
open Classical Finset

variable {n t q : ℕ} {K J : Type} [Field K] [Finite J]

/-- Only actual sorted positions are read; no padding on short alphabets. -/
def boxPoints (q n : ℕ) := univ.filter (fun z : Positions 4 n => Box q z)

theorem box_card (q n : ℕ) : (boxPoints q n).card ≤ 216*q^5 := by
  let D := boxPoints q n
  let σ (z : ↥D) := Tuple.sort fun a => (z.val a).val
  have good (z : ↥D) : Box q z.val := (mem_filter.mp z.property).2
  let encode (z : ↥D) : Equiv.Perm (Fin 4) × Fin (Nat.sqrt q) × Fin q ×
      Fin (3*q*Nat.sqrt q) × Fin (3*q*q) :=
    (σ z, ⟨_,(good z).1⟩, ⟨_,(good z).2.1⟩, ⟨_,(good z).2.2.1⟩, ⟨_,(good z).2.2.2⟩)
  have inj : Function.Injective encode := by
    intro z w eq
    have perm : σ z = σ w := congrArg Prod.fst eq
    have letters : ∀ i, z.val (σ z i) = w.val (σ w i) := by
      intro i
      apply Fin.ext
      fin_cases i
      · exact congrArg (fun p => p.2.1.val) eq
      · exact congrArg (fun p => p.2.2.1.val) eq
      · exact congrArg (fun p => p.2.2.2.1.val) eq
      · exact congrArg (fun p => p.2.2.2.2.val) eq
    rw [← perm] at letters
    exact Subtype.ext (funext fun a => by obtain ⟨i,rfl⟩ := (σ z).surjective a; exact letters i)
  have count := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin] at count
  refine count.trans ?_
  rw [show Nat.factorial 4 = 24 by decide]
  calc
    _ = 216 * q^4 * (Nat.sqrt q * Nat.sqrt q) := by ring
    _ ≤ 216 * q^4 * q := Nat.mul_le_mul_left _ (Nat.sqrt_le q)
    _ = _ := by ring

def fourMap (q : ℕ) (x : Parameters 4 n → K) :
    Table (Fin 4) (Fin n) K →ₗ[K] (↥(boxPoints q n) → K) :=
  (LinearMap.funLeft K K (Subtype.val : ↥(boxPoints q n) → Positions 4 n)).comp (axisChange x)

/-- The product basis works for every quotient containing the proper
generators. In particular the dual certificate is chosen only after the
quotient and the class; its rank is bounded across every cut at once. -/
theorem quotient_four {r : J → ℕ} (B : Subfield K) [Infinite B] (hq : 0 < q)
    (G : ∀ j, System (univ : Finset (Fin 4)) (Fin n) K (r j))
    (size : ∀ j, r j ≤ q) (fixed : ∀ j i, ((G j).D i).card + 2 ≤ 4) :
    ∃ x : Parameters 4 n → K, (∀ a, x a ∈ B) ∧ Function.Injective (axisChange x) ∧
      ∀ j, ∀ W ≤ (G j).space, IncludesProper (G j) W →
        ∀ u ∈ (G j).space, u ∉ W → ∃ f : Table (Fin 4) (Fin n) K,
          (∀ v ∈ W, (∑ z, f z * axisChange x v z) = 0) ∧
          (∑ z, f z * axisChange x u z) = 1 ∧ (∀ z, f z ≠ 0 → Box q z) ∧
          ∀ (S : Fin 4 → Prop) [DecidablePred S], (cutMatrix S f).rank ≤ 74*q*q := by
  obtain ⟨x,base,inj,down⟩ := common_down B (fun j => (G j).space)
  obtain ⟨P,act⟩ := basis_sketch x
  refine ⟨x,base,inj,?_⟩
  rw [← act] at inj down ⊢
  intro j W sub proper u mem hu
  have lower := down j
  rw [space_image inj] at lower
  have sub' : W.map (P.act univ) ≤ (P.image (G j)).space := by
    rw [← space_image inj]
    exact Submodule.map_mono sub
  have prop' : IncludesProper (P.image (G j)) (W.map (P.act univ)) := by
    intro i hi v hv
    obtain ⟨w,hw,eq⟩ := local_onto inj ((G j).D i) v hv
    refine ⟨_,proper i hi w hw,?_⟩
    rw [P.split ((G j).sub i) ((G j).depends i) hw,eq]
    rfl
  have fail : P.act univ u ∉ W.map (P.act univ) := by
    rintro ⟨v,hv,eq⟩
    exact hu (inj eq ▸ hv)
  obtain ⟨f,kill,supp,zero,one⟩ := separator _ toLex sub' prop' _ (P.map_mem _ mem) fail
  obtain ⟨fit,rank⟩ := finish_four (G:=P.image (G j)) (e:=toLex) hq (size j) (fixed j) lower kill supp
  refine ⟨f,fun v hv => zero _ (Submodule.mem_map_of_mem hv),one,fit,?_⟩
  intro S _
  refine (fullCut_rank (X:=fun _ : Fin 4 => Fin n) f S).ge.trans ((rank _).trans ?_)
  split
  · exact le_rfl
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- The unpadded common map for four input axes, after singleton elimination.
The targets and numbers of generators may vary over the finite family. -/
theorem common_four {r : J → ℕ} (B : Subfield K) [Infinite B] (hq : 0 < q)
    (G : ∀ j, System (univ : Finset (Fin 4)) (Fin n) K (r j))
    (size : ∀ j, r j < q) (fixed : ∀ j i, ((G j).D i).card + 2 ≤ 4)
    (T : J → Table (Fin 4) (Fin n) K) :
    ∃ x : Parameters 4 n → K, (∀ a, x a ∈ B) ∧ Function.Injective (axisChange x) ∧
      Fintype.card ↥(boxPoints q n) ≤ 216*q^5 ∧
      (∀ j, fourMap q x (T j) ∈ (G j).space.map (fourMap q x) ↔ T j ∈ (G j).space) ∧
      (∀ v : Table (Fin 4) (Fin n) K, (∀ z, v z ∈ B) → ∀ i, fourMap q x v i ∈ B) ∧
      ∀ j, T j ∉ (G j).space → ∃ f : Table (Fin 4) (Fin n) K,
        (∀ v ∈ (G j).space, (∑ z, f z * axisChange x v z) = 0) ∧
        (∑ z, f z * axisChange x (T j) z) = 1 ∧ (∀ z, f z ≠ 0 → Box q z) ∧
        ∀ (S : Fin 4 → Prop) [DecidablePred S], (cutMatrix S f).rank ≤ 74*q*q := by
  obtain ⟨x,base,inj,detect⟩ := quotient_four (r:=fun j => r j + 1) B hq
    (fun j => (G j).pencil (T j) (on_univ _)) size (fun j => pencil_fixed (by decide) (fixed j) _)
  have cert (j) (fail : T j ∉ (G j).space) := detect j (G j).space
    (by rw [pencil_space]; exact le_sup_left) (pencil_proper _ _) (T j)
    (by rw [pencil_space]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) fail
  refine ⟨x,base,inj,by rw [Fintype.card_coe]; exact box_card _ _,?_,?_,cert⟩
  · intro j
    refine ⟨?_,fun h => Submodule.mem_map_of_mem h⟩
    rintro ⟨v,hv,eq⟩
    by_contra fail
    obtain ⟨f,zero,one,fit,_⟩ := cert j fail
    apply one_ne_zero (α:=K)
    rw [← one,← zero v hv]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : f z = 0
    · simp [h]
    exact congrArg (f z * ·) (congrFun eq.symm ⟨z,mem_filter.mpr ⟨mem_univ _,fit z h⟩⟩)
  · intro v hv i
    change (∑ j : Positions 4 n, (∏ a, x (a,i.val a,j a)) * v j) ∈ B
    exact B.sum_mem fun j _ => B.mul_mem (B.prod_mem fun _ _ => base _) (hv j)

#check box_card
#print axioms box_card
#check quotient_four
#print axioms quotient_four
#check common_four
#print axioms common_four
end SliceCore.Block.Joint.GridTest
