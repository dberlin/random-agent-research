module

public import PairTests
public import ColumnWidth
public import SubfieldDirection
public import SeparateBlocks

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module PairTests
variable {I V J F : Type} [Field F] [Fintype I] [Fintype V] [Nonempty V]
  [Fintype J] {A : Finset I} {t : ℕ}

/-- Sum the column spaces before choosing the direction. The extra generator
is the target, so the width is charged on the homogenized system. -/
private theorem tested_columns (G : System A V F t) (s : I) (T : Table I V F) (h : On A T)
    {p q : I} (hne : p ≠ q) (axes : A.erase s = {p,q})
    (e : V → V → I → V) (hp : ∀ x y, e x y p = x) (hq : ∀ x y, e x y q = y)
    (f : Dual F (V → V → F)) (hf : Test (G.localPart s) e f) :
    ∃ W : Submodule F (V → F), finrank F W ≤ (t+1) * Nat.sqrt (2*(t+1)) ∧
      ∀ v ∈ G.equations s T h, (fun z => f (readGrid e (v z))) ∈ W := by
  let H := G.pencil T h
  obtain ⟨kill,a,b,rep⟩ := hf
  have pos : 0 < Nat.sqrt (2*(t+1)) := Nat.sqrt_pos.mpr (by omega)
  choose W small mem using fun i => column_width hne e hp hq pos f a b rep
    ((H.D i).erase s) (axes ▸ Finset.erase_subset_erase s (H.sub i)) (H.shared s i)
    (by rw [← axes]; exact H.shared_on s i)
  let L : ((i : Fin (t+1)) → W i) →ₗ[F] (V → F) :=
    { toFun := fun x => ∑ i, (x i).val
      map_add' := by intros; simp [Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum] }
  refine ⟨L.range,L.finrank_range_le.trans ?_,?_⟩
  · rw [Module.finrank_pi_fintype]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => small i
  rintro _ ⟨U,inside,rfl⟩
  obtain ⟨v,dep,eq⟩ := H.split_rows s inside
  refine ⟨fun i => ⟨_,mem i (v i) (dep i)⟩,?_⟩
  funext z
  have localMem := eq z
  rw [show (H.localPart s).space = (G.localPart s).space from G.pencil_local s T h] at localMem
  have hz := kill _ localMem
  rw [map_sub,map_sum,map_sub,map_sum,sub_eq_zero] at hz
  change (∑ i, fun y => f (readGrid e (H.shared s i y * v i))) z = _
  rw [Finset.sum_apply]
  exact hz.symm

/-- The direction avoids a separate small space for each test. Taking a
single generic linear combination of the tests could destroy their rank. -/
theorem three_direction (B : Subfield F) [Infinite B]
    (G : J → System A V F t) (T : J → Table I V F) (dep : ∀ j, On A (T j))
    (s : I) (two : (A.erase s).card = 2) (X : Finset V) (u : V) (hu : u ∈ X)
    (large : (t+1) * Nat.sqrt (2*(t+1)) < X.card) :
    ∃ a : V → F, (∀ v, a v ∈ B) ∧ a u = 1 ∧ (∀ v ∉ X, a v = 0) ∧
      ∀ j, (G j).Safe s (T j) (dep j) a := by
  have : Infinite F := Infinite.of_injective (Subtype.val : B → F) Subtype.val_injective
  obtain ⟨p,q,ne,axes⟩ := Finset.card_eq_two.mp two
  let e (x y : V) (i : I) := if i = p then x else y
  have hp (x y : V) : e x y p = x := ite_eq_left rfl
  have hq (x y : V) : e x y q = y := ite_eq_right ne.symm
  choose S valid detect using fun j => finite_detection (Test ((G j).localPart s) e)
  let K := (j : J) × ↥(S j)
  choose W size inside using fun k : K => tested_columns (G k.1) s (T k.1) (dep k.1)
    ne axes e hp hq k.2.val (valid _ _ k.2.property)
  obtain ⟨a,ma,one,supp,escape⟩ := escape_columns B X u hu W (fun k => (size k).trans_lt large)
  refine ⟨a,ma,one,supp,?_⟩
  intro j w hw
  obtain ⟨U,mem,eq⟩ := hw
  have onW : On (A.erase s) w := by
    have h := ((G j).pencil (T j) (dep j)).on_space mem |>.row s u
    simpa only [eq,one,one_smul] using h
  by_contra bad
  obtain ⟨f,ok,nonzero⟩ := separates e hp hq ((G j).localPart s) axes w onW bad
  apply nonzero
  apply detect j _ _ f ok
  intro g hg
  by_contra nz
  let k : K := ⟨j,g,hg⟩
  apply escape k
  have h := inside k _ ⟨U,mem,eq⟩
  have ha := (W k).smul_mem (g (readGrid e w))⁻¹ h
  convert ha using 1
  funext z
  change a z = (g (readGrid e w))⁻¹ * g (readGrid e (a z • w))
  rw [map_smul,map_smul,smul_eq_mul,mul_left_comm,inv_mul_cancel₀ nz,mul_one]

/-- Theorem 13: one product sketch of width q floor(sqrt(2q)) on each
of three axes separates all the listed failures and respects the subfield. -/
theorem three_width (A : Finset I) (three : A.card = 3) (t : ℕ) (B : Subfield F) [Infinite B]
    (G : J → System A V F t) (T : J → Table I V F)
    (dep : ∀ j, On A (T j)) (bad : ∀ j, T j ∉ (G j).space) :
    ∃ (P : Sketch A V F) (S : I → Finset V),
      (∀ i ∈ A, (S i).card ≤ (t+1) * Nat.sqrt (2*(t+1))) ∧ P.Small S ∧
      (∀ j, P.act A (T j) ∉ (P.image (G j)).space) ∧
      ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ x, P.act A U x ∈ B := by
  let R (S : I → Finset V) := ∃ P : Sketch A V F, P.Small S ∧
    (∀ j, P.act A (T j) ∉ (P.image (G j)).space) ∧
    ∀ U : Table I V F, (∀ x, U x ∈ B) → ∀ x, P.act A U x ∈ B
  have full : R (fun _ => Finset.univ) :=
    ⟨Sketch.ident, by intro D _ f _ x _ i _; exact Finset.mem_univ _, bad, fun _ h => h⟩
  suffices ∃ S, (∀ i ∈ A, (S i).card ≤ (t+1) * Nat.sqrt (2*(t+1))) ∧ R S by
    obtain ⟨S,size,P,small,keep⟩ := this
    exact ⟨P,S,size,small,keep⟩
  apply minimum_box R full
  rintro S ⟨P,small,keep,preserve⟩ s hs large
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt large)
  have two : (A.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs,three]
  obtain ⟨a,mem,one,supp,safe⟩ := three_direction B (fun j => P.image (G j))
    (fun j => P.act A (T j)) (fun j => P.localize (Finset.Subset.refl _) (dep j))
    s two (S s) u hu large
  refine ⟨u,hu,P.chain (project A s u a),smaller_sketch P small s u a one supp,?_,?_⟩
  · intro j
    rw [image_chain]
    exact (P.image (G j)).safe_project s (P.act A (T j))
      (P.localize (Finset.Subset.refl _) (dep j)) (keep j) hs a (safe j) u
      (project A s u a) (project_apply A s u a)
  · intro U hU x
    change (project A s u a).act A (P.act A U) x ∈ B
    rw [project_apply,ite_eq_left hs]
    exact B.sub_mem (preserve U hU x) (B.mul_mem (mem _) (preserve U hU _))

#check three_direction
#print axioms three_direction
#check three_width
#print axioms three_width
end SliceCore.Block
