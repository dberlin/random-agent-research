module
public import ThreeModel

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical

variable {I : Type}

/-- Deleting coordinate `i` is injective on the accepting inputs. -/
def Safe (x y z : Point I) (i : I) : Prop :=
  ∀ a b : Point I, triple x y z a = true → triple x y z b = true →
    (∀ k, k ≠ i → a k = b k) → a = b

private def geoEdge (a b : Point I) (i : I) : Prop :=
  a i ≠ b i ∧ ∀ k, k ≠ i → a k = b k

private theorem geo_unsafe_edge {x y z : Point I} {i : I} (h : ¬ Safe x y z i) :
    geoEdge x y i ∨ geoEdge y z i ∨ geoEdge z x i := by
  by_contra noEdge
  apply h
  intro a b ha hb same
  by_contra ab
  have diff : a i ≠ b i := by
    intro eq
    apply ab
    funext k
    by_cases e : k = i
    · exact e.symm ▸ eq
    · exact same k e
  have fwd : geoEdge a b i := ⟨diff, same⟩
  have rev : geoEdge b a i := ⟨diff.symm, fun k hk => (same k hk).symm⟩
  simp only [triple, decide_eq_true_iff] at ha hb
  grind

/-- In full span, two distinct edge directions would leave every third
coordinate constant on the three vertices. -/
theorem sensitive_pair [Fintype I] (x y z : Point I) (full : Full x y z)
    (big : 3 ≤ Fintype.card I) (i j : I) (ne : i ≠ j) : Safe x y z i ∨ Safe x y z j := by
  have lt : ({i, j} : Finset I).card < (univ : Finset I).card := by
    simpa [ne] using (show 2 < Fintype.card I from big)
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert, mem_singleton, not_or] at hk
  by_contra! bad
  have ei := geo_unsafe_edge bad.1
  have ej := geo_unsafe_edge bad.2
  have nonconstant := full k
  unfold geoEdge at ei ej
  grind

/-- The three accepting points cannot be paired by flipping a coordinate. -/
theorem triple_essential (x y z : Point I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (i : I) :
    ∃ a b : Point I, (∀ k, k ≠ i → a k = b k) ∧ triple x y z a ≠ triple x y z b := by
  let flip : Point I → Point I := fun a k => if k = i then !(a k) else a k
  have twice (a : Point I) : flip (flip a) = a := by
    funext k
    by_cases e : k = i <;> simp [flip, e]
  have moves (a : Point I) : flip a ≠ a := by
    intro eq
    have := congrFun eq i
    simp [flip] at this
  by_contra! fixed
  have closed (a : Point I) (ha : a = x ∨ a = y ∨ a = z) :
      flip a = x ∨ flip a = y ∨ flip a = z := by
    have eq := fixed a (flip a) (fun k hk => by simp [flip, hk])
    simpa only [triple, decide_eq_true_iff] using
      (show triple x y z (flip a) = true from eq.symm.trans (by simp [triple, ha]))
  have inj : Function.Injective flip := Function.Involutive.injective twice
  rcases closed x (Or.inl rfl) with ex | ex | ex
  · exact moves x ex
  · have ey : flip y = x := by rw [← ex, twice]
    rcases closed z (Or.inr (Or.inr rfl)) with ez | ez | ez
    · exact yz (inj (ey.trans ez.symm))
    · exact xz (inj (ex.trans ez.symm))
    · exact moves z ez
  · have ez : flip z = x := by rw [← ex, twice]
    rcases closed y (Or.inr (Or.inl rfl)) with ey | ey | ey
    · exact yz (inj (ey.trans ez.symm))
    · exact moves y ey
    · exact xy (inj (ex.trans ey.symm))

/-- A distinct triple is neither constant nor a signed input. -/
theorem triple_not_avail_nil (x y z : Point I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ¬ Avail [] (triple x y z) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp xy
  obtain ⟨a, b, same, diff⟩ := triple_essential x y z xy xz yz i
  rintro (⟨_, const⟩ | ⟨j, _, signed⟩ | ⟨g, hg, _⟩)
  · exact diff ((const a).trans (const b).symm)
  · have agree : x j = y j := by
      apply Bool.xor_left_inj.mp
      exact (signed x).symm.trans ((by simp [triple] : triple x y z x = triple x y z y).trans
        (signed y))
    have ji : j ≠ i := by rintro rfl; exact hi agree
    apply diff
    rw [signed a, signed b]
    exact Bool.xor_left_inj.mpr (same j ji)
  · cases hg

#check Safe
#check sensitive_pair
#check triple_essential
#check triple_not_avail_nil
#print axioms sensitive_pair
#print axioms triple_essential
#print axioms triple_not_avail_nil
end ThreePoint
