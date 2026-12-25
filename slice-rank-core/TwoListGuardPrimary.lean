module

public import TwoListGuardSector

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

variable {I J P F : Type} {X Y : I → Type} {a c : I} [Field F] [Fintype I] {n : ℕ}

/-- Point rows on an intrinsic unmarked prefix; later axes are dummy indices. -/
def point (A : Finset I) (F : Type) [Field F] (y x : ∀ i, Y i) : F :=
  if ∀ i ∈ A, x i = y i then 1 else 0

/-- A common list of fixed supports and, for each primary label, a generator
system with a detecting annihilator. No marker or ambient padding occurs here. -/
def Primary (A : Finset I) (F : Type) [Field F] (cuts : Fin n → Cut I)
    (p : P → ∀ i, Y i) : Prop :=
  ∀ r, ∃ (g : Fin n → (∀ i, Y i) → F) (φ : ((∀ i, Y i) → F) →ₗ[F] F),
    Fixed cuts g ∧ (∀ s, s ≠ r → ∃ u, Free cuts u ∧ point A F (p s) = eval g u) ∧
    (∀ u, Free cuts u → φ (eval g u) = 0) ∧ φ (point A F (p r)) ≠ 0

variable [∀ i, Nonempty (Y i)]

private def extend (e : ∀ i, Y i ↪ X i) (B : Finset I) (f : (∀ i, Y i) → F)
    (x : ∀ i, X i) :=
  if ∀ i ∈ B, x i ∈ Set.range (e i) then f (fun i => Function.invFun (e i) (x i)) else 0

private theorem extend_dep (e : ∀ i, Y i ↪ X i) {B : Finset I} {f : (∀ i, Y i) → F}
    (hf : Dep B f) : Dep B (extend e B f) := by
  intro x y h
  have same : (∀ i ∈ B, x i ∈ Set.range (e i)) ↔ ∀ i ∈ B, y i ∈ Set.range (e i) :=
    forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]
  have eq := hf (fun i => Function.invFun (e i) (x i)) (fun i => Function.invFun (e i) (y i))
    (fun i hi => congrArg (Function.invFun (e i)) (h i hi))
  simp only [extend,same,eq]

/-- Zero-extend the fixed factors on the copied prefix, mask the multipliers
only on their free prefix axes, and read a putative generation back. Thus
mixed sectors impose no hypothesis on the unmarked separator. -/
theorem Sector.of_primary (D : Sector X J a c) (star : X c) (p : P → ∀ i, Y i)
    (e : ∀ i, Y i ↪ X i) (embed : ∀ y : ∀ i, Y i, D.good star (fun i => e i (y i)))
    (label : X D.target → P) (inj : ∀ j z w, D.live j z → D.live j w → label z = label w → z = w)
    (copy : ∀ z, ∀ i ∈ D.past, D.pt z i = e i (p (label z) i))
    (sys : Primary D.past F D.cuts p) : D.Separates F star := by
  intro j w live
  obtain ⟨g,φ,dg,other,kill,nz⟩ := sys (label w)
  let G (k) := extend e (D.cuts k).fixed (g k)
  refine ⟨G,fun k => extend_dep e (dg k),?_,?_⟩
  · intro z hz ne
    obtain ⟨u,du,eq⟩ := other (label z) (fun he => ne (inj j z w hz live he))
    let U (k) (x : ∀ i, X i) :=
      if ∀ i ∈ D.past, i ∈ (D.cuts k).rest → x i ∈ Set.range (e i)
      then u k (fun i => Function.invFun (e i) (x i)) else 0
    refine ⟨U,fun k x y same => ?_,fun x _ => ?_⟩
    · have iff : (∀ i ∈ D.past, i ∈ (D.cuts k).rest → x i ∈ Set.range (e i)) ↔
          ∀ i ∈ D.past, i ∈ (D.cuts k).rest → y i ∈ Set.range (e i) :=
        forall_congr' fun i => forall_congr' fun _ => forall_congr' fun hi => by rw [same i hi]
      have h := du k (fun i => Function.invFun (e i) (x i)) (fun i => Function.invFun (e i) (y i))
        (fun i hi => congrArg (Function.invFun (e i)) (same i hi))
      simp only [U,iff,h]
    · by_cases hit : ∀ i ∈ D.past, x i ∈ Set.range (e i)
      · let y (i) := Function.invFun (e i) (x i)
        have row : D.row F z x = point D.past F (p (label z)) y := by
          have iff : (∀ i ∈ D.past, x i = D.pt z i) ↔ ∀ i ∈ D.past, y i = p (label z) i := by
            refine forall_congr' fun i => forall_congr' fun hi => ?_
            rw [copy z i hi,← (e i).injective.eq_iff (a := y i),show e i (y i) = x i from
              Function.invFun_eq (hit i hi)]
          unfold Sector.row point
          split <;> rename_i h
          · exact (ite_eq_left (iff.mp h)).symm
          · exact (ite_eq_right (mt iff.mpr h)).symm
        rw [row,eq]
        refine sum_congr rfl fun k _ => ?_
        have gk : ∀ i ∈ (D.cuts k).fixed, x i ∈ Set.range (e i) :=
          fun i hi => hit i (D.early k hi)
        have uk : ∀ i ∈ D.past, i ∈ (D.cuts k).rest → x i ∈ Set.range (e i) :=
          fun i hi _ => hit i hi
        simp only [G,extend,U,ite_eq_left gk,ite_eq_left uk,y]
      · have no : ¬ ∀ i ∈ D.past, x i = D.pt z i := fun h =>
          hit fun i hi => ⟨_,((h i hi).trans (copy z i hi)).symm⟩
        rw [Sector.row,ite_eq_right no]
        symm
        refine sum_eq_zero fun k _ => ?_
        by_cases good : ∀ i ∈ (D.cuts k).fixed, x i ∈ Set.range (e i)
        · have bad : ¬ ∀ i ∈ D.past, i ∈ (D.cuts k).rest → x i ∈ Set.range (e i) := by
            intro h
            apply hit
            intro i hi
            by_cases b : i ∈ (D.cuts k).fixed
            · exact good i b
            · exact h i hi (mem_sdiff.mpr ⟨mem_univ _,b⟩)
          simp only [U,ite_eq_right bad,mul_zero]
        · simp only [G,extend,ite_eq_right good,zero_mul]
  · rintro ⟨u,du,eq⟩
    let push (y : ∀ i, Y i) (i : I) := e i (y i)
    let v (k) (y : ∀ i, Y i) := u k (push y)
    have dv : Free D.cuts v := fun k y z h => du k _ _ (fun i hi => congrArg (e i) (h i hi))
    have row : point D.past F (p (label w)) = eval g v := by
      funext y
      have iff : (∀ i ∈ D.past, push y i = D.pt w i) ↔ ∀ i ∈ D.past, y i = p (label w) i :=
        forall_congr' fun i => forall_congr' fun hi => by
          rw [copy w i hi]; exact (e i).injective.eq_iff
      have point_eq : point D.past F (p (label w)) y = D.row F w (push y) := by
        unfold point Sector.row
        split <;> rename_i h
        · exact (ite_eq_left (iff.mpr h)).symm
        · exact (ite_eq_right (mt iff.mp h)).symm
      rw [point_eq,eq _ (embed y)]
      refine sum_congr rfl fun k _ => ?_
      have back : (fun i => Function.invFun (e i) (push y i)) = y :=
        funext fun i => Function.leftInverse_invFun (e i).injective _
      have gk : ∀ i ∈ (D.cuts k).fixed, push y i ∈ Set.range (e i) := fun i _ => ⟨_,rfl⟩
      change G k (push y) * u k (push y) = g k y * u k (push y)
      simp only [G,extend,ite_eq_left gk,back]
    exact nz (row.symm ▸ kill v dv)

#check Primary
#check Sector.of_primary
#print axioms Sector.of_primary
end SliceCore.Block.Joint.TwoList
