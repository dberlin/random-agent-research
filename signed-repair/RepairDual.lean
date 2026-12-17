module
public import RepairRetraction
@[expose] public section
noncomputable section
namespace SignedRepair.Box
open Finset Filter Topology Module SignedRepair.Finite

abbrev V (J : Type) := J → ℝ
abbrev Price (J : Type) := V J →ₗ[ℝ] ℝ
variable {X J : Type} [Fintype X]

/-- The moment map, written as a sum of columns. -/
def push (A : X → V J) (x : X → ℝ) : V J := ∑ i, x i • A i

theorem push_eq (A : X → V J) (x : X → ℝ) : push A x = Finite.image A x := by
  funext j; simp [push,Finite.image,dot,Finset.sum_apply]

theorem push_add (A : X → V J) (x y : X → ℝ) : push A (x+y) = push A x + push A y := by
  simp only [push,Pi.add_apply,add_smul,sum_add_distrib]

theorem push_scale (A : X → V J) (x : X → ℝ) (t : ℝ) : push A (t • x) = t • push A x := by
  simp only [push,Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum]

theorem push_sub (A : X → V J) (x y : X → ℝ) : push A (x-y) = push A x - push A y := by
  simp only [push,Pi.sub_apply,sub_smul,sum_sub_distrib]

def gap (A : X → V J) (c : X → ℝ) (l : Price J) (i : X) := c i - l (A i)
def ties (A : X → V J) (c : X → ℝ) (l : Price J) := univ.filter fun i => gap A c l i = 0

def Generic (A : X → V J) (c : X → ℝ) := ∀ l, LinearIndependent ℝ (fun i : ties A c l => A i)

def Full (A : X → V J) := ∀ d : Price J, (∀ i, d (A i) = 0) → d = 0

theorem mem_ties {A : X → V J} {c : X → ℝ} {l : Price J} {i : X} :
    i ∈ ties A c l ↔ gap A c l i = 0 := by simp [ties]

/-- Finitely many proper hyperplanes can be avoided in any prescribed
    open orthant, perturbing along a normal to each hyperplane in turn. -/
theorem avoid {K : Type} (sig : X → ℝ) (hs : ∀ i, sig i ≠ 0) (d : K → X → ℝ)
    (hd : ∀ k, ∃ i, d k i ≠ 0) (s : Finset K) :
    ∃ c : X → ℝ, (∀ i, 0 < sig i * c i) ∧ ∀ k ∈ s, dot (d k) c ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨sig,fun i => mul_self_pos.mpr (hs i),by simp⟩
  | @insert k s _ ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases hz : dot (d k) c = 0
    · let f (t : ℝ) := c + t • d k
      have h0 : f 0 = c := by simp [f]
      have hsg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < sig i * f t i := by
        apply eventually_all.mpr; intro i
        have ht : Continuous (fun t => sig i * f t i) := by
          simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; fun_prop
        exact ht.continuousAt.tendsto.eventually_const_lt (by simpa [h0] using hc i)
      have hne : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j ∈ s, dot (d j) (f t) ≠ 0 := by
        apply (eventually_all_finset s).mpr; intro j hj
        have ht : Continuous (fun t => dot (d j) (f t)) := by
          unfold dot; apply continuous_finsetSum; intro i _
          simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; fun_prop
        exact ht.continuousAt.eventually_ne (by simpa [h0] using he j hj)
      obtain ⟨t,ht,h1,h2⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
        ((hsg.and hne).filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨f t,h1,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · have eq : dot (d j) (f t) = dot (d j) c + t * dot (d j) (d j) := by
          simp only [dot,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
            mul_sum,mul_left_comm t]
        rw [eq,hz,zero_add]
        obtain ⟨i,hi⟩ := hd j
        exact mul_ne_zero ht.ne' (fun h => hi (congrFun (dotProduct_self_eq_zero.mp h) i))
      · exact h2 j hj
    · exact ⟨c,hc,fun j hj => (mem_insert.mp hj).elim (fun h => h.symm ▸ hz) (he j)⟩

theorem generic_exists (A : X → V J) (sig : X → ℝ) (hs : ∀ i, sig i ≠ 0) :
    ∃ c : X → ℝ, (∀ i, 0 < sig i * c i) ∧ Generic A c := by
  classical
  let K := {S : Finset X // ¬ LinearIndependent ℝ (fun i : S => A i)}
  choose d he hz hd using fun k : K => relation A k.val k.property
  obtain ⟨c,hc,hn⟩ := avoid sig hs d hd univ
  refine ⟨c,hc,fun l => ?_⟩
  by_contra h
  let k : K := ⟨ties A c l,h⟩
  apply hn k (mem_univ _)
  have hv : push A (d k) = 0 := (push_eq _ _).trans (hz k)
  calc
    dot (d k) c = l (push A (d k)) := by
      simp only [dot,push,map_sum,map_smul,smul_eq_mul]
      apply sum_congr rfl; intro i _
      by_cases hi : i ∈ ties A c l
      · rw [show c i = l (A i) from sub_eq_zero.mp (mem_ties.mp hi)]
      · rw [he k i hi,zero_mul,zero_mul]
    _ = 0 := by rw [hv,map_zero]

variable (A : X → V J) (c : X → ℝ)

def Spanning (l : Price J) := ⊤ ≤ Submodule.span ℝ (Set.range (fun i : ties A c l => A i))

abbrev Vertex := {l : Price J // Spanning A c l}

variable {A c}

def basis (g : Generic A c) (l : Vertex A c) := Basis.mk (g l.val) l.property

@[simp] theorem basis_apply (g : Generic A c) (l : Vertex A c) (i : ties A c l.val) :
    basis g l i = A i := Basis.mk_apply _ _ _

theorem missing {l : Price J} (h : ¬ Spanning A c l) :
    ∃ d : Price J, d ≠ 0 ∧ ∀ i ∈ ties A c l, d (A i) = 0 := by
  unfold Spanning at h
  obtain ⟨d,hd,hs⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_of_le_not_ge le_top h)
  exact ⟨d,hd,fun i hi => hs (Submodule.subset_span (Set.mem_range_self (f := fun j : ties A c l => A j) ⟨i,hi⟩))⟩

variable [Fintype J]

theorem encode_vertex (g : Generic A c) :
    ∃ f : Vertex A c → (Fin (Fintype.card J) → X), Function.Injective f := by
  have h (l : Vertex A c) : Fintype.card ↥(ties A c l.val) = Fintype.card J :=
    (finrank_eq_card_basis (basis g l)).symm.trans (finrank_pi ℝ)
  let e (l : Vertex A c) := Fintype.equivFinOfCardEq (h l)
  let f (l : Vertex A c) (i) := ((e l).symm i).val
  refine ⟨f,?_⟩
  intro l r he; apply Subtype.ext; apply (basis g l).ext; intro i
  have hv : i.val = ((e r).symm (e l i)).val := by
    have := congrFun he (e l i); simpa only [f,Equiv.symm_apply_apply] using this
  have hi : i.val ∈ ties A c r.val := hv.symm ▸ ((e r).symm (e l i)).property
  rw [basis_apply]
  exact (sub_eq_zero.mp (mem_ties.mp i.property)).symm.trans (sub_eq_zero.mp (mem_ties.mp hi))
end SignedRepair.Box
