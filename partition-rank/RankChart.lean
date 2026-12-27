module

public import RankFrame

@[expose] public section
noncomputable section
namespace PartitionRank.Chart.Frame
open Classical Finset

variable {k : ℕ} {J X F R : Type*} [Field F] [Fintype X] [Fintype J] [CommRing R]
variable {E : System k J X F} {allow : (Fin k → Set X) → Prop}
variable (G : Frame E allow)

def unitInv (i : Fin k) := ((G.B i).mat (E.M (RingHom.id F) G.z i)).det⁻¹

def shift (φ : F →+* R) (h : Fin k → X → R) (i : Fin k) (x : X) := φ (G.z i x) + h i x

def At (φ : F →+* R) (h z : Fin k → X → R) :=
  ∀ i, z i = (G.B i).adjust (E.M φ z i) (φ (G.unitInv i)) (G.shift φ h i)

theorem origin : G.At (RingHom.id F) 0 G.z := by
  intro i
  have eq : G.shift (RingHom.id F) 0 i = G.z i := by ext; simp [shift]
  rw [eq]
  exact ((G.B i).fixed _ _ _ (inv_mul_cancel₀ (G.unit i))
    ((E.solves_iff _ _).mp G.solves i)).symm

/-- The polynomial recursion is triangular: later rows do not occur in
earlier pivots. This constructs a single chart, not one chart per side. -/
theorem exists_at (φ : F →+* R) (h : Fin k → X → R) : ∃ z, G.At φ h z := by
  let f (z : Fin k → X → R) (i : Fin k) :=
    (G.B i).adjust (E.M φ z i) (φ (G.unitInv i)) (G.shift φ h i)
  have aux (n : ℕ) : ∃ z, ∀ i : Fin k, i.val < n → z i = f z i := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      by_cases ne : n < k
      · let a : Fin k := ⟨n,ne⟩
        let w := Function.update z a (f z a)
        refine ⟨w,?_⟩
        intro i hi
        have e : f w i = f z i := by
          have eq : E.M φ w i = E.M φ z i := E.causal φ i fun l hl => by
            have hn : l.val < a.val := Nat.lt_of_lt_of_le hl (Nat.le_of_lt_succ hi)
            exact Function.update_of_ne (ne_of_lt (show l < a from hn)) _ _
          unfold f; rw [eq]
        rw [e]
        by_cases he : i = a
        · rw [he]; exact Function.update_self _ _ _
        · rw [show w i = z i from Function.update_of_ne he _ _]
          exact hz i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun e => he (Fin.ext e)))
      · exact ⟨z,fun i _ => hz i (by omega)⟩
  obtain ⟨z,hz⟩ := aux k
  exact ⟨z,fun i => hz i i.isLt⟩

theorem unique {φ : F →+* R} {h z w : Fin k → X → R} (hz : G.At φ h z) (hw : G.At φ h w) :
    z = w := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => rw [hz i,hw i,E.causal φ i ih]

theorem natural {S : Type*} [CommRing S] {φ : F →+* R} {h z : Fin k → X → R}
    (hz : G.At φ h z) (ψ : R →+* S) :
    G.At (ψ.comp φ) (fun i x => ψ (h i x)) (fun i x => ψ (z i x)) := by
  intro i
  funext x
  change ψ (z i x) = _
  rw [hz i,(G.B i).natural]
  simp only [E.natural,shift,Function.comp_def,map_add,RingHom.comp_apply]
  rfl

theorem stays {h z : Fin k → X → F} (hz : G.At (RingHom.id F) h z)
    (A : Fin k → Set X) (old : ∀ i, G.C i ⊆ A i) (hh : System.Supported A h) :
    System.Supported A z := by
  intro i x hx
  rw [hz i]
  apply (G.B i).support _ _ _ (fun l => old i (G.old i l)) _ x hx
  intro y hy
  simp [shift,G.support i y (fun e => hy (old i e)),hh i y hy]

/-- At each regular point the partial solution extends by zero. Maximality
then holds on the enlarged box, so the selected rows solve *all* constraints. -/
theorem solves_at {h z : Fin k → X → F} (hz : G.At (RingHom.id F) h z)
    (A : Fin k → Set X) (ok : allow A) (old : ∀ i, G.C i ⊆ A i) (hh : System.Supported A h)
    (ne : E.witness G.B (RingHom.id F) z ≠ 0) : E.Solves (RingHom.id F) z := by
  let M := E.M (RingHom.id F) z
  have supp := G.stays hz A old hh
  have step (i : Fin k) : width (M i) (A i) = (G.B i).n ∧
      ∀ j, ∑ x, M i j x * z i x = 0 := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let w (j : Fin k) := if j < i then z j else 0
      have agree (j : Fin k) (hj : j ≤ i) : E.M (RingHom.id F) w j = M j :=
        E.causal _ _ fun l lt => ite_eq_left (lt_of_lt_of_le lt hj)
      have sw : System.Supported A w := by
        intro l x hx; unfold w; split; exact supp l x hx; rfl
      have sol : E.Solves (RingHom.id F) w := by
        rw [E.solves_iff]
        intro l j
        by_cases hl : l < i
        · rw [agree l hl.le,show w l = z l from ite_eq_left hl]; exact (ih l hl).2 j
        · simp [w,hl]
      have le := G.max A ok w sw sol i (fun j lt => by rw [agree j lt.le]; exact (ih j lt).1)
      rw [agree i le_rfl] at le
      have unit : ((G.B i).mat (M i)).det ≠ 0 := prod_ne_zero_iff.mp ne i (mem_univ _)
      have inside (l : Fin (G.B i).n) : (G.B i).v l ∈ A i := old i (G.old i l)
      have eq := le_antisymm le (lower (width_spec _ _) (G.B i).u (G.B i).v inside unit)
      have bound := width_spec (M i) (A i)
      rw [eq] at bound
      refine ⟨eq,close bound (G.B i).u (G.B i).v inside unit (z i) (supp i) ?_⟩
      intro l
      rw [hz i]
      exact (G.B i).solves _ _ _ l
  exact (E.solves_iff _ _).mpr fun i => (step i).2

end PartitionRank.Chart.Frame
end
