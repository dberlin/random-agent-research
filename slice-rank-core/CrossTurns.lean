module
public import CrossTurnsHigh

@[expose] public section
noncomputable section
namespace SliceCore.Corner.Cross
open Module Block Block.TensorBasis Band.Geometry
variable {K I : Type} [Field K] [Fintype I] [LinearOrder I] {m n p q : ℕ}
  {S U : Submodule K (Grid m n p → K)}

private theorem cycle_required {a b c x y z : ℕ}
    (h : required 4 q (b+c+a) (pair b c a) y z x) :
    required 4 q (a+b+c) (pair a b c) x y z := by
  have hp : pair b c a = pair a b c := by unfold pair; omega
  rw [hp, show b+c+a = a+b+c by omega] at h
  rcases h with ⟨hy,hz,hx⟩ | h | h | h
  · exact .inl ⟨hx,hy,hz⟩
  · exact .inr (.inr (.inr h))
  · exact .inr (.inl (by unfold high at *; rwa [add_comm x y, max_comm x y]))
  · exact .inr (.inr (.inl (by unfold high at *; rwa [add_comm x z, max_comm x z])))

private def Guarded (H : Presentation S U q) (A : AxisCut H.X) (B : AxisCut H.Y)
    (C : AxisCut H.Z) (e : Grid A.size B.size C.size ≃ I) (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ L : Grid A.size B.size C.size → K,
    (∀ t, L t ≠ 0 → t ∈ Leads e (U.map (tripleMap A.out B.out C.out))) →
    (∀ v ∈ S, (∑ t, L t * tripleMap A.out B.out C.out v t) = 0) →
    ∀ i, L i ≠ 0 → P i.1.val i.2.1.val i.2.2.val → ∀ X Y Z : ℕ,
    X ≤ finrank K H.X + (i.1.val+1) → Y ≤ finrank K H.Y + (i.2.1.val+1) →
    Z ≤ finrank K H.Z + (i.2.2.val+1) →
    probeEnvelope 4 q X Y Z ∧
    required 4 q (finrank K H.X + finrank K H.Y + finrank K H.Z)
      (pair (finrank K H.X) (finrank K H.Y) (finrank K H.Z)) X Y Z

private def Rule (K I : Type) [Field K] [Fintype I] [LinearOrder I] (q : ℕ)
    (P : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ {m n p : ℕ} {S U : Submodule K (Grid m n p → K)} (H : Presentation S U q),
    S ≤ U → Best U → ∀ (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
    (e : Grid A.size B.size C.size ≃ I), Priority e →
    IsLowerSet (Leads e (U.map (tripleMap A.out B.out C.out))) → Guarded H A B C e P

private theorem cycle_rule {P : ℕ → ℕ → ℕ → Prop} (h : Rule K I q P) :
    Rule K I q (fun x y z => P y z x) := by
  intro m n p S U H sub best A B C e order down L supp ann i nz guard X Y Z hx hy hz
  have ord : Priority (rotateIndex.trans e) := by
    intro u v lt
    apply order (rotateIndex u) (rotateIndex v)
    change 4^u.2.2.val + 4^u.1.val + 4^u.2.1.val < (4:ℕ)^v.2.2.val + 4^v.1.val + 4^v.2.1.val
    omega
  have eq : (U.map rotate).map (tripleMap B.out C.out A.out) =
      (U.map (tripleMap A.out B.out C.out)).map rotate := by
    rw [← Submodule.map_comp, ← Submodule.map_comp, rotate_triple_comp]
  obtain ⟨curved,band⟩ := h (turn H) (Submodule.map_mono sub) best.rotate B C A
    (rotateIndex.trans e) ord (eq.symm ▸ isLowerSet_leads_rotate down) (rotate L)
    (by
      intro t ht
      rw [eq, leads_rotate]
      exact supp (rotateIndex t) ht)
    (by
      rintro _ ⟨v,hv,rfl⟩
      rw [← rotate_triple]
      exact (Equiv.sum_comp rotateIndex (fun t => L t * tripleMap A.out B.out C.out v t)).trans (ann v hv))
    (rotateIndex.symm i) nz guard Y Z X hy hz hx
  refine ⟨?_,cycle_required band⟩
  rcases curved with a|b|c
  · exact .inr (.inl a)
  · exact .inr (.inr b)
  · exact .inl c

theorem all_axes (H : Presentation S U q) (sub : S ≤ U) (best : Best U)
    (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z) (e : Grid A.size B.size C.size ≃ I)
    (order : Priority e) (down : IsLowerSet (Leads e (U.map (tripleMap A.out B.out C.out))))
    (high : ∀ {m n p : ℕ} {S U : Submodule K (Grid m n p → K)} (H : Presentation S U q),
      S ≤ U → Best U → ∀ (A : AxisCut H.X) (B : AxisCut H.Y) (C : AxisCut H.Z)
      (e : Grid A.size B.size C.size ≃ I), Priority e →
      IsLowerSet (Leads e (U.map (tripleMap A.out B.out C.out))) → High H A B C e) :
    All H A B C e := by
  have last : Rule K I q (fun x y z => x ≤ z ∧ y ≤ z) := by
    intro m n p S U H sub best A B C e order down L supp ann i nz guard
    exact high H sub best A B C e order down L supp ann i nz guard.1 guard.2
  intro L supp ann i nz
  by_cases z : i.1.val ≤ i.2.2.val ∧ i.2.1.val ≤ i.2.2.val
  · exact last H sub best A B C e order down L supp ann i nz z
  by_cases x : i.2.1.val ≤ i.1.val ∧ i.2.2.val ≤ i.1.val
  · exact cycle_rule last H sub best A B C e order down L supp ann i nz x
  exact cycle_rule (cycle_rule last) H sub best A B C e order down L supp ann i nz (by omega)

#check all_axes
#print axioms all_axes
end SliceCore.Corner.Cross
