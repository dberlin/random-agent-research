module

public import SlackNest

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Proxy Module
variable {V F : Type} [Field F] [Fintype V] {S A B : Finset V} {m : ℕ}

/-- The first component forbids deletion of a protected letter. The second
annihilates every column of its section. -/
private def measure (D : Decoder F A) : (V → F) →ₗ[F] ((↥A → F) × (↥A → F)) where
  toFun a := (fun v => a v, fun v => a ⬝ᵥ D.lift (Pi.single v.val 1))
  map_add' _ _ := Prod.ext rfl (funext fun _ => add_dotProduct _ _ _)
  map_smul' _ _ := Prod.ext rfl (funext fun _ => smul_dotProduct _ _ _)

private theorem measured {D : Decoder F A} {a : V → F} (h : measure D a = 0) :
    (∀ v ∈ A, a v = 0) ∧ ∀ y, a ⬝ᵥ D.lift y = 0 := by
  refine ⟨fun v hv => congrFun (congrArg Prod.fst h) ⟨v,hv⟩,?_⟩
  intro y
  rw [Box.interpolate, dotProduct_sum]
  apply Finset.sum_eq_zero
  intro v hv
  have eq : a ⬝ᵥ D.lift (Pi.single v 1) = 0 := congrFun (congrArg Prod.snd h) ⟨v,hv⟩
  rw [dotProduct_smul,eq,smul_zero]

theorem protected_relation (P : Decoder F A) (Q : Decoder F B)
    (W : Submodule F (V → F)) (codim : finrank F ((V → F) ⧸ W) ≤ m)
    (large : m + 2*(A.card+B.card) < S.card) :
    ∃ u ∈ S, u ∉ A ∧ u ∉ B ∧ ∃ a ∈ W, a u = 1 ∧ (∀ v ∉ S, a v = 0) ∧
      (∀ y, a ⬝ᵥ P.lift y = 0) ∧ ∀ y, a ⬝ᵥ Q.lift y = 0 := by
  let incl : (↥S → F) →ₗ[F] (V → F) := {
    toFun := fun f v => if h : v ∈ S then f ⟨v,h⟩ else 0
    map_add' := by intro f g; ext v; by_cases h : v ∈ S <;> simp [h]
    map_smul' := by intro c f; ext v; by_cases h : v ∈ S <;> simp [h] }
  let L := (W.mkQ.prod ((measure P).prod (measure Q))).comp incl
  have noninj : ¬ Function.Injective L := by
    intro hinj
    have k := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe] at k
    omega
  obtain ⟨f,g,eq,ne⟩ := Function.not_injective_iff.mp noninj
  obtain ⟨v,hv⟩ := Function.ne_iff.mp ne
  let b := incl (f-g)
  have nz : b v ≠ 0 := by simpa [b,incl,v.property] using sub_ne_zero.mpr hv
  let a := (b v)⁻¹ • b
  have one : a v = 1 := inv_mul_cancel₀ nz
  have zero : (W.mkQ.prod ((measure P).prod (measure Q))) a = 0 := by
    rw [show a = _ from (rfl : a = (b v)⁻¹ • b),map_smul]
    change (b v)⁻¹ • L (f-g) = 0
    rw [map_sub,eq,sub_self,smul_zero]
  have hW : W.mkQ a = 0 := congrArg Prod.fst zero
  have hP : measure P a = 0 := congrArg Prod.fst (congrArg Prod.snd zero)
  have hQ : measure Q a = 0 := congrArg Prod.snd (congrArg Prod.snd zero)
  obtain ⟨p0,p1⟩ := measured hP
  obtain ⟨q0,q1⟩ := measured hQ
  exact ⟨v,v.property,fun h => one_ne_zero (one.symm.trans (p0 v h)),
    fun h => one_ne_zero (one.symm.trans (q0 v h)),a,by simpa using hW,one,
    fun w hw => by simp [a,b,incl,hw],p1,q1⟩

omit [Fintype V] in
theorem fixed_iff (D : Decoder F A) (y : V → F) :
    y ∈ D.sectionMap.range ↔ D.lift y = y := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [← D.sectionMap_lift]
    simp only [Decoder.sectionMap_restrict]
  · intro h
    exact ⟨_,(D.sectionMap_lift y).trans h⟩

/-- Compose the old section with the cut. This determines the new decoder,
so its image continues to contain both protected images. -/
theorem erase_decoder (D : Decoder F S) (u : V) (hu : u ∈ S) (a : V → F) (one : a u = 1)
    (supp : ∀ v ∉ S, a v = 0) :
    ∃ L : Decoder F (S.erase u), L.lift = (cut a (D.lift (Pi.single u 1))).comp D.lift := by
  let b := D.lift (Pi.single u 1)
  let L := (cut a b).comp D.lift
  have off (v) (hv : v ∈ S) (ne : v ≠ u) : b v = 0 := by simp [b,D.section_eq _ v hv,ne]
  have ab : a ⬝ᵥ b = 1 := by
    rw [dotProduct,Finset.sum_eq_single_of_mem u (Finset.mem_univ u)]
    · simp [b,D.section_eq _ u hu,one]
    intro v _ ne
    by_cases hv : v ∈ S
    · rw [off v hv ne,mul_zero]
    · rw [supp v hv,zero_mul]
  have kill : L (Pi.single u 1) = 0 := by
    change b - (a ⬝ᵥ b) • b = 0
    rw [ab,one_smul,sub_self]
  refine ⟨⟨L,?_,?_⟩,rfl⟩
  · intro y z eq
    have lift : D.lift y = D.lift (z + (y u - z u) • Pi.single u 1) := by
      apply D.localize
      intro v hv
      by_cases ne : v = u
      · subst v; simp
      · simp [ne, eq v (Finset.mem_erase.mpr ⟨ne,hv⟩)]
    calc
      L y = L (z + (y u - z u) • Pi.single u 1) := congrArg (cut a b) lift
      _ = L z := by rw [map_add,map_smul,kill,smul_zero,add_zero]
  · intro y v hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    change D.lift y v - (a ⬝ᵥ D.lift y) * b v = y v
    rw [off v mem ne,mul_zero,sub_zero,D.section_eq y v mem]

#check protected_relation
#print axioms protected_relation
#check erase_decoder
#print axioms erase_decoder
end SliceCore.Block.Rectangular.Slack
