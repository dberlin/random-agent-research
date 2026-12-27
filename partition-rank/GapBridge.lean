module

public import GapHybrid
public import GapWeyl

@[expose] public section
noncomputable section
namespace PureWords.Gap
open Classical Finset Matrix Module

/-- The uniform estimates before adjusting to an integer budget. -/
def Raw (F : Type*) [Field F] (c l : ℝ) : Prop :=
  ∃ (I W : Type) (_ : Fintype I) (_ : Fintype W) (T : I → I → W → W → F)
    (t : ℕ) (i j : I), i ≠ j ∧ CutBound T t ∧ (t : ℝ) ≤ c ∧
    ∀ s, BorderAt T s → l ≤ s

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    {G : Type} [Fintype G] [DecidableEq G] {p k : ℕ} [NeZero p]

abbrev Words (k : ℕ) (G : Type) := Fin k → G

def row (c : ZMod p) (i : Words k G) (s : Fin k × G) : ZMod p :=
  (if i s.1 = s.2 then 1 else 0) - if s.1.val = 0 then c else 0

def col (p : ℕ) (j : Words k G) (s : Fin k × G) : ZMod p := if j s.1 = s.2 then 1 else 0

omit [NeZero p] in
theorem phase (hk : 0 < k) (c : ZMod p) (i j : Words k G) :
    row c i ⬝ᵥ col p j = ((agree univ i j).card : ZMod p) - c := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  simp only [col,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq,row,sum_sub_distrib]
  let z : Fin k := ⟨0,hk⟩
  have hz (x : Fin k) : x.val = 0 ↔ x = z := by rw [Fin.ext_iff]
  simp [hz,agree]

/-- The lower and upper certificates need different rectangle hypotheses:
unrestricted on the full matrix over F, and phase-supported on each cut over K. -/
theorem build (hk : 0 < k) (ng : 2 ≤ Fintype.card G) (ψ : AddChar (ZMod p) K)
    (hp : ψ.IsPrimitive) (hn : (p:K) ≠ 0) {e : ℕ} (b : Basis (Fin e) F K)
    (he : 1 ≤ e) (he' : e ≤ 2) (c : ZMod p) (bad : (k : ZMod p) ≠ c)
    (f : ℕ → F) (diag : f k ≠ 0)
    (global : Rect (fun _ _ => True) (fun i j : Words k G => f (agree univ i j).card)
      ((Fintype.card G : ℝ)^k / 4))
    {price : ℝ} (hprice : 0 ≤ price)
    (cuts : ∀ P Q : Set (Words k G), Disjoint P Q → ∃ g,
      Rect (fun i j => ((agree univ i j).card : ZMod p) = c) g price ∧
      ∀ i ∈ P, ∀ j ∈ Q, g i j = algebraMap F K (f (agree univ i j).card))
    (m : ℕ) : Raw F (m * (p:ℝ)^(k*Fintype.card G) * price * 8)
      (m * (p:ℝ)^(k*Fintype.card G) * (Fintype.card G:ℝ)^k / 4) := by
  let I := Words k G
  let W := Space (Fin k × G) p m
  let a := row (G := G) (k := k) c
  let d := col (G := G) (k := k) p
  let A := Z ψ m ∘ a
  let B := X m K ∘ d
  let u (i j : I) := f (agree univ i j).card
  let v (i j : I) := algebraMap F K (u i j)
  have supported : ∀ P Q : Set I, Disjoint P Q → ∃ g, Rect (fun i j => a i ⬝ᵥ d j = 0) g price ∧
      ∀ i ∈ P, ∀ j ∈ Q, g i j = v i j := by
    intro P Q hd
    obtain ⟨g,hg,eq⟩ := cuts P Q hd
    exact ⟨g,hg.weaken fun i j h => by rw [show a i ⬝ᵥ d j = _ from phase hk c i j,h,sub_self],eq⟩
  have lift := descend_cut b (weyl_cut ψ m hp hn a d v supported)
  have nw : (Fintype.card W : ℝ) = m * (p:ℝ)^(k*Fintype.card G) := by
    simp [W,Space,ZMod.card,mul_comm]
  have ni : (Fintype.card I : ℝ) = (Fintype.card G:ℝ)^k := by simp [I,Words]
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp ng
  obtain ⟨x,y,ne⟩ := exists_pair_ne G
  refine ⟨I,W × Fin e,inferInstance,inferInstance,_,_,fun _ => x,fun _ => y,
    fun h => ne (congrFun h ⟨0,hk⟩),lift,?_,?_⟩
  · change ((⌊price⌋₊ * Fintype.card W * e^3 : ℕ) : ℝ) ≤ _
    push_cast
    rw [nw,mul_comm (⌊price⌋₊ : ℝ)]
    have he8 : (e:ℝ)^3 ≤ 8 := by exact_mod_cast (show e^3 ≤ 8 by interval_cases e <;> decide)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le hprice) (by positivity)) he8
      (by positivity) (by positivity)
  intro s hs
  have comm (i j : I) (ne : i ≠ j) (nz : u i j ≠ 0) : Commute (A i) (B j) := by
    obtain ⟨g,hg,eq⟩ := supported {i} {j} (Set.disjoint_singleton.mpr ne)
    have z := hg.support i j (by rw [eq i rfl j rfl]; exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr nz)
    exact (show B j * A i = A i * B j by
      unfold A B; simp only [Function.comp_apply,weyl,z,AddChar.map_zero_eq_one,one_smul]).symm
  have same (i : I) : (agree univ i i).card = k := by simp [agree,I]
  have inv (i : I) := weyl_inv ψ m hp (a i) (d i)
    (by rw [show a i ⬝ᵥ d i = _ from phase hk c i i,same]; exact sub_ne_zero.mpr bad)
  have bd := descend_lower b A B u global (fun i j => by unfold u; rw [agree_symm]) comm inv
    (fun i => by unfold u; rw [same]; exact diag) (t := s) hs
  change (Fintype.card W : ℝ) * e * Fintype.card I ≤ 2*s +
    2*(Fintype.card W * (e : ℝ) * ((Fintype.card G:ℝ)^k / 4)) at bd
  rw [ni,nw] at bd
  have hh : (1:ℝ) ≤ e := by exact_mod_cast he
  have h := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ m * (p:ℝ)^(k*Fintype.card G) * (Fintype.card G:ℝ)^k by positivity)
  linarith only [bd,h]

end PureWords.Gap
end
