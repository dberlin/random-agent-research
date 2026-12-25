module

public import SlackExampleTrace
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.SlackExample
open Classical Finset FullPair Joint.TwoList Rectangular

variable {J F E : Type} [Field F] [Field E] {t k q e : ℕ}

/-- The marker assignment and all row entries are uniform over field extensions. -/
theorem map_data (M : Markers t k) (g : F →+* E) (j : J) (x : Cell J t k) :
    g (data F M j x) = data E M j x := by
  have hd {A : Type} (a b : A) : g (d a b) = d a b := by
    by_cases h : a = b <;> simp [d,h]
  unfold data
  split
  · generalize (x out : Index J t k).2 = l
    rcases l with (a | i | a) | z | ⟨a,b,z⟩
    · simp only [row,diag,dot,map_mul,hd]
    · simp only [row,diag,map_mul,hd]
      cases (x last : Tail t k) with
      | none => simp only [batch,hd]
      | some z => rcases z with ⟨_,_⟩; simp only [batch,map_mul,hd]
    · simp only [row,diag,dot,map_mul,hd]
    · simp only [row,dot,map_mul,hd]
    · simp only [row,dot,map_mul,hd]
  · exact map_zero _

variable [Fintype J]

/-- The singled-out cut is `O | XYZ`; all the other terms have an input
block fixed and a multiplier on its complement. Exclusion tests only changes
of those multipliers, not changes of the fixed generators. -/
def Contains (M : Markers t k) (q e : ℕ) (W : Submodule F (Index J t k → F)) : Prop :=
  ∀ (j : J) (I : Type) [Fintype I] (c : I → Cut Axis) (g u : I → Cell J t k → F)
    (a : Index J t k → F) (h : Cell J t k → F),
    Fintype.card I + 1 < q → Fintype.card I + 1 ≤ rank (allowed true) (data F M j) + e →
    co.pat ∈ family true → (∀ i, (c i).pat ∈ family true ∧ out ∉ (c i).fixed) →
    Fixed c g → Free c u → Dep co.rest h →
    (∀ x, data F M j x = eval g u x + a (x out) * h x) →
    (¬ ∃ v, Free c v ∧ ∀ x, data F M j x = eval g v x) → a ∈ W

theorem indicator (M : Markers t k) (j : J) (p : Primary t k) (hq : 5*t+k+k*k+2 < q)
    (he : k*k+2 ≤ e) (W : Submodule F (Index J t k → F)) (h : Contains M q e W) :
    (fun o => d o (mark j p)) ∈ W := by
  obtain ⟨u,hu,eq⟩ := erase_mem F M j p
  let H : Cell J t k → F := dot (plain (px p.1)) (plain (py p.2.1)) (some p.2.2)
  refine h j _ (cut p) (gen p) u _ H (by rw [slot_card]; omega)
    (by rw [slot_card,data_rank]; omega) (Or.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))))
    ?_ (fixed p) hu ?_ ?_ (obstruction F M j p)
  · intro i
    obtain ⟨ok,away⟩ := legal p i
    exact ⟨by simp only [family,Set.mem_ofPred_eq] at ok ⊢; tauto,away⟩
  · intro x y same
    simp only [H,dot,same fst (rest_mem _ _ (by decide)),
      same snd (rest_mem _ _ (by decide)),same last (rest_mem _ _ (by decide))]
  · intro x
    rw [← eq]
    by_cases hx : (x out : Index J t k) = mark j p
    · rcases p with ⟨a,b,z⟩
      simp only [erased,ite_eq_left hx,zero_add,show d (x out) (mark j (a,b,z)) = (1 : F)
        from ite_eq_left hx,one_mul]
      unfold data
      rw [hx]
      simp [mark,row,H]
    · simp only [erased,ite_eq_right hx,show d (x out) (mark j p) = (0 : F)
        from ite_eq_right hx,zero_mul,add_zero]

private def label (z : J × Primary t k) := mark z.1 z.2

omit [Fintype J] in
private theorem inject : Function.Injective (label (J := J) (t := t) (k := k)) := by
  rintro ⟨j,p⟩ ⟨i,r⟩ eq
  simpa [label,mark] using eq

private theorem count : Fintype.card (J × Primary t k) = Fintype.card J * (t^3*k) := by
  simp only [Primary,Batch,Fintype.card_prod,Fintype.card_fin]; ring

theorem dimension (M : Markers t k) (hq : 5*t+k+k*k+2 < q) (he : k*k+2 ≤ e)
    (W : Submodule F (Index J t k → F)) (h : Contains M q e W) :
    Fintype.card J * (t^3*k) ≤ Module.finrank F W := by
  let v := fun z : J × Primary t k => (⟨fun o => d o (label z),indicator M z.1 z.2 hq he W h⟩ : W)
  have li : LinearIndependent F v := by
    apply linearIndependent_iff'.mpr
    intro S c eq z hz
    have ev := congrArg (fun w : W => (w : Index J t k → F) (label z)) eq
    simpa [v,d,sum_apply,inject.eq_iff,hz] using ev
  rw [← count]
  exact li.fintype_card_le_finrank

theorem output_count (M : Markers t k) (hq : 5*t+k+k*k+1 < q) (he : k*k+1 ≤ e)
    (S : ∀ i, Finset (Grid J t k i)) (keep : Good M F q e S) :
    Fintype.card J * (t^3*k) ≤ (S out).card := by
  have sub : univ.image (label (J := J) (t := t) (k := k)) ⊆ S out := by
    intro o ho
    obtain ⟨z,_,rfl⟩ := mem_image.mp ho
    exact retain_mark M z.1 z.2 hq he S keep
  have bound := card_le_card sub
  rwa [card_image_of_injective _ inject,card_univ,count] at bound

private theorem parameters (s q e : ℕ) (hq : 100 ≤ q) (he : 3 ≤ e) :
    ∃ t k : ℕ, 1 ≤ k ∧ k+2 ≤ t ∧ 5*t+k+k*k+2 < q ∧ k*k+2 ≤ e ∧
      s*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * (s * (t^3*k)) := by
  let t := q / 10
  let n := min (e-2) t
  let k := Nat.sqrt n
  have ht : 10 ≤ t := by unfold t; omega
  have hk : 0 < k := Nat.sqrt_pos.mpr (by unfold n; omega)
  have lo : k*k ≤ n := Nat.sqrt_le _
  have hi : n < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have a : k*k ≤ t := lo.trans (min_le_right _ _)
  have b : k*k ≤ e-2 := lo.trans (min_le_left _ _)
  have room : k+2 ≤ t := by nlinarith
  have scale : q ≤ 20*t := by unfold t; omega
  have big : 1 + min e q ≤ 20*n := by unfold n; omega
  have root : Nat.sqrt (1 + min e q) + 1 ≤ 10*k := by
    have step := Nat.mul_le_mul (show k+1 ≤ 2*k by omega) (show k+1 ≤ 2*k by omega)
    nlinarith [Nat.sqrt_le (1 + min e q)]
  refine ⟨t,k,hk,room,?_,by omega,?_⟩
  · have : 10*t ≤ q := by unfold t; omega
    omega
  calc
    _ ≤ s*(20*t)^3*(10*k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 3)) root
    _ = _ := by ring

/-- Theorem 25, interpolation range. The same assignment of rows works
simultaneously over all fields. The bound uses an upper rounding of the
square root; no asymptotic interpretation of the integer inequality is needed. -/
theorem sharp (J : Type) [Fintype J] (q e : ℕ) (hq : 100 ≤ q) (he : 3 ≤ e) :
    ∃ (t k : ℕ) (M : Markers t k), 1 ≤ k ∧ k+2 ≤ t ∧ 5*t+k+k*k+2 < q ∧ k*k+2 ≤ e ∧
      ∀ (F : Type) [Field F],
        (∀ j : J, ∀ b, rank (allowed b) (data F M j) = 5*t+k) ∧
        (∀ S : ∀ i, Finset (Grid J t k i), Good M F q e S →
          Fintype.card J*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * (S out).card) ∧
        (∀ W : Submodule F (Index J t k → F), Contains M q e W →
          Fintype.card J*q^3*(Nat.sqrt (1 + min e q) + 1) ≤ 80000 * Module.finrank F W) := by
  obtain ⟨t,k,hk,room,len,slack,bound⟩ := parameters (Fintype.card J) q e hq he
  obtain ⟨M⟩ := markers_exist room
  refine ⟨t,k,M,hk,room,len,slack,fun F _ => ⟨data_rank F M,?_,?_⟩⟩
  · exact fun S h => bound.trans (Nat.mul_le_mul_left _ (output_count M (by omega) (by omega) S h))
  · exact fun W h => bound.trans (Nat.mul_le_mul_left _ (dimension M len slack W h))

#check map_data
#print axioms map_data
#check indicator
#print axioms indicator
#check output_count
#print axioms output_count
#check dimension
#print axioms dimension
#check sharp
#print axioms sharp
end SliceCore.Block.SlackExample
