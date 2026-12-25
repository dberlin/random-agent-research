module
public import WeightedMargins
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset

variable {n : ℕ} {μ : Fin n → ℝ} {B : ℝ} {P : (Fin n → ℝ) → ℝ}

private def Attained (μ : Fin n → ℝ) (x : ℝ) : Prop :=
  ∃ a : Fin n → ℕ, (∑ i, (a i : ℝ) * μ i) = x

private theorem Attained.single (μ : Fin n → ℝ) (i : Fin n) : Attained μ (μ i) := by
  exact ⟨fun j => if i = j then 1 else 0, by simp⟩

private theorem Attained.add {x y : ℝ} (hx : Attained μ x) (hy : Attained μ y) :
    Attained μ (x + y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨fun i => a i + b i, by simp only [Nat.cast_add, add_mul, sum_add_distrib]⟩

private theorem Attained.max {x y : ℝ} (hx : Attained μ x) (hy : Attained μ y) :
    Attained μ (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

/-- Every cost derivation admits a budget given by a natural combination of prices. -/
theorem Cost.tight (h : Cost μ B P) :
    ∃ a : Fin n → ℕ, Cost μ (∑ i, (a i : ℝ) * μ i) P ∧ (∑ i, (a i : ℝ) * μ i) ≤ B := by
  induction h with
  | const c => exact ⟨fun _ => 0, by simp [Cost.const]⟩
  | var i =>
    obtain ⟨a,ha⟩ := Attained.single μ i
    exact ⟨a, by rw [ha]; exact ⟨Cost.var i,le_rfl⟩⟩
  | add _ _ ih jh =>
    obtain ⟨a,hp,ha⟩ := ih
    obtain ⟨b,hq,hb⟩ := jh
    obtain ⟨c,hc⟩ := Attained.max (μ:=μ) ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨c,?_⟩
    rw [hc]
    exact ⟨(hp.mono (le_max_left _ _)).add (hq.mono (le_max_right _ _)),max_le ha hb⟩
  | mul _ _ ih jh =>
    obtain ⟨a,hp,ha⟩ := ih
    obtain ⟨b,hq,hb⟩ := jh
    obtain ⟨c,hc⟩ := Attained.add (μ:=μ) ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨c, by rw [hc]; exact ⟨hp.mul hq, add_le_add ha hb⟩⟩
  | mono _ hab ih =>
    obtain ⟨a,hp,ha⟩ := ih
    exact ⟨a,hp,ha.trans hab⟩

/-- Include a seed price so the maximum also exists for an empty family. -/
private theorem Attained.bound {ι : Type} [Fintype ι] {x : ℝ}
    (hx : Attained μ x) (hxB : x ≤ B) (f : ι → ℝ)
    (hf : ∀ i, Attained μ (f i)) (hle : ∀ i, f i ≤ B) :
    ∃ y, Attained μ y ∧ y ≤ B ∧ x ≤ y ∧ ∀ i, f i ≤ y := by
  let g : Option ι → ℝ := fun j => j.elim x f
  obtain ⟨j,_,hj⟩ := exists_max_image univ g univ_nonempty
  refine ⟨g j,?_,?_,hj none (mem_univ _),fun i => hj (some i) (mem_univ _)⟩
  · cases j with
    | none => exact hx
    | some i => exact hf i
  · cases j with
    | none => exact hxB
    | some i => exact hle i

/-- Tighten all roots at a common half-budget, charging each active generator
before doubling. The same polynomial and both identities are preserved. -/
theorem Certified.tight (h : Certified μ B P) :
    ∃ a : Fin n → ℕ, Certified μ (∑ i, (a i : ℝ) * μ i) P ∧ (∑ i, (a i : ℝ) * μ i) ≤ B := by
  obtain ⟨hP,m,r,p,q,hm,hp,hq,plus,minus⟩ := h
  obtain ⟨a,ha,haB⟩ := hP.tight
  obtain ⟨b,hb,hbB⟩ := hm.tight
  have hbase : Attained μ (∑ i, (b i : ℝ) * μ i) := ⟨b,rfl⟩
  choose c hc hcB using fun j => (hp j).tight
  obtain ⟨x,hx,hxB,hbx,hcx⟩ := hbase.bound hbB (fun j => ∑ i, (c j i : ℝ) * μ i)
    (fun j => ⟨c j,rfl⟩) hcB
  have gen (k : Fin n × Fin r) : ∃ z, Attained μ z ∧ z ≤ B/2 ∧
      (q k.1 k.2 = 0 ∨ Cost μ (z - μ k.1) (q k.1 k.2)) := by
    rcases hq k.1 k.2 with hz|hg
    · exact ⟨x,hx,hxB,.inl hz⟩
    obtain ⟨d,hd,hdB⟩ := hg.tight
    refine ⟨_,Attained.add (μ:=μ) ⟨d,rfl⟩ (Attained.single μ k.1),
      le_sub_iff_add_le.mp hdB,.inr ?_⟩
    rwa [add_sub_cancel_right]
  choose z hz hzB hzq using gen
  obtain ⟨y,hy,hyB,hxy,hzy⟩ := hx.bound hxB z hz hzB
  obtain ⟨e,he⟩ := Attained.max (μ:=μ) ⟨a,rfl⟩ (hy.add hy)
  refine ⟨e,?_⟩
  rw [he]
  have half : y ≤ max (∑ i, (a i : ℝ) * μ i) (y+y) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_two]
    exact le_max_right _ _
  refine ⟨⟨ha.mono (le_max_left _ _),m,r,p,q,hb.mono (hbx.trans (hxy.trans half)),
    fun j => (hc j).mono ((hcx j).trans (hxy.trans half)),?_,plus,minus⟩,
    max_le haB (by linarith only [hyB])⟩
  intro i j
  exact (hzq (i,j)).imp_right fun hg => hg.mono (sub_le_sub ((hzy (i,j)).trans half) le_rfl)

#check Cost.tight
#print axioms Cost.tight
#check Certified.tight
#print axioms Certified.tight
end PartialComposition.Weighted
