module
public import DepthProofCube

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Word Finset
open scoped Classical

variable {ι κ : Type}

abbrev TestFn (ι : Type) := (ι → Bool) → Bool

/-- Only certificates for the indicated output bit are required. -/
def Cert (r : ℕ) (b : Bool) (f : TestFn ι) :=
  ∀ x, f x = b → ∃ s : Finset ι, s.card ≤ r ∧ ∀ y, (∀ i ∈ s, y i = x i) → f y = b

/-- Number of gates of fan-in at most w above the final width-r normal form. -/
def Thin (w r : ℕ) : ℕ → Bool → TestFn ι → Prop
  | 0,b,f => Cert r b f
  | k+1,b,f => ∃ n ≤ w, ∃ g : Fin n → TestFn ι, (∀ i, Thin w r k (!b) (g i)) ∧
      ∀ x, f x = b ↔ ∃ i, g i x = b

def Project (σ : (κ → Bool) → ι → Bool) := ∀ i,
    (∀ x y, σ x i = σ y i) ∨ ∃ j, ∀ x y, x j = y j → σ x i = σ y i

theorem Thin.project {σ : (κ → Bool) → ι → Bool} (hσ : Project σ)
    {w r k : ℕ} {b : Bool} {f : TestFn ι} (hf : Thin w r k b f) :
    Thin w r k b (fun x => f (σ x)) := by
  induction k generalizing b f with
  | zero =>
    change Cert r b f at hf
    change Cert r b _
    intro x hx
    obtain ⟨s,hs,he⟩ := hf (σ x) hx
    have h (i : ι) : ∃ t : Finset κ, t.card ≤ 1 ∧ ∀ y, (∀ j ∈ t, y j = x j) → σ y i = σ x i := by
      rcases hσ i with h|⟨j,h⟩
      · exact ⟨∅,by simp,fun y _ => h y x⟩
      · exact ⟨{j},by simp,fun y hy => h y x (hy j (by simp))⟩
    choose t ht hv using h
    refine ⟨s.biUnion t,?_,fun y hy => he (σ y) (fun i hi => hv i y (fun j hj =>
      hy j (mem_biUnion.mpr ⟨i,hi,hj⟩)))⟩
    exact card_biUnion_le.trans ((sum_le_card_nsmul s _ 1 (fun i _ => ht i)).trans (by simpa using hs))
  | succ k ih =>
    obtain ⟨n,hn,g,hg,h⟩ := hf
    exact ⟨n,hn,fun i x => g i (σ x),fun i => ih (hg i),fun x => h (σ x)⟩

theorem cylinder [Fintype ι] [DecidableEq ι] (s : Finset ι) (a : ι → Bool) :
    fair (fun x => ind (∀ i ∈ s, x i = a i)) = (1/2)^s.card := by
  unfold fair
  simp only [ind_all]
  have e (x : ι → Bool) (i : ι) : ind (i ∈ s → x i = a i) =
      if i ∈ s then ind (x i = a i) else 1 := by by_cases h : i ∈ s <;> simp [h]
  simp only [e]
  rw [factor _ (fun i b => if i ∈ s then ind (b = a i) else 1)]
  have hb (i : ι) : (∑ b, coin (1/2) b * (if i ∈ s then ind (b = a i) else 1)) =
      if i ∈ s then (1/2:ℝ) else 1 := by
    by_cases h : i ∈ s <;> cases ha : a i <;> norm_num [coin,ind,h]
  simp only [hb,prod_ite_mem,univ_inter,prod_const]

theorem fair_mono [Fintype ι] [DecidableEq ι] {f g : (ι → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    fair f ≤ fair g := by
  rw [fair_eq,fair_eq]
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (by positivity))

theorem fair_union [Fintype ι] [DecidableEq ι] {n w : ℕ} (hn : n ≤ w)
    (P : Fin n → (ι → Bool) → Prop) {Q : (ι → Bool) → Prop} (h : ∀ x, Q x → ∃ i, P i x)
    (ε : ℝ) (hε : 0 ≤ ε) (hp : ∀ i, fair (fun x => ind (P i x)) ≤ ε) :
    fair (fun x => ind (Q x)) ≤ w * ε := by
  have hb := union_bound (wt (fun _ : ι => coin (1/2)))
    (pos _ (fun _ => coin_pos (by norm_num) (by norm_num))) univ P ε (fun i _ => hp i)
  refine le_trans (fair_mono (g := fun x => ind (∃ i ∈ univ, P i x)) ?_) (hb.trans ?_)
  · intro x
    by_cases e : Q x
    · obtain ⟨i,hi⟩ := h x e
      rw [ind_yes (show ∃ i ∈ univ, P i x from ⟨i,mem_univ _,hi⟩)]; exact ind_le _
    · rw [ind_no e]; exact ind_pos _
  · rw [card_univ,Fintype.card_fin]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε

def Coding (σ : (ι → Bool) → Tape) := ∀ q, (∃ b, ∀ x, σ x q = b) ∨
    ∃ i, ∀ x, σ x q = x i

theorem put_coding (n : ℕ) : Coding (fun x : Fin n → Bool => put empty x) := by
  intro q
  by_cases h : q < n
  · exact Or.inr ⟨⟨q,h⟩,fun x => put_empty x ⟨q,h⟩⟩
  · exact Or.inl ⟨false,fun x => by simp [put,len,h,readBit]⟩

theorem single_gate [Fintype ι] [DecidableEq ι] {σ : (ι → Bool) → Tape} (hσ : Coding σ)
    {w : ℕ} {b : Bool} {f : Predicate} (hf : Shape w 1 (!b) f) (r : ℕ) :
    ∃ g : TestFn ι, Cert r b g ∧ fair (fun x => ind (g x ≠ f (σ x))) ≤ (1/2)^r := by
  by_cases ha : ∃ a, f (σ a) = b
  · obtain ⟨a,ha⟩ := ha
    obtain ⟨n,_,l,hl,he⟩ := hf
    let s := univ.filter (fun i : ι => ∃ j < n, ∀ x, l j (σ x) = l j (σ a) ↔ x i = a i)
    have hc (x) : f (σ x) = b ↔ ∀ i ∈ s, x i = a i := by
      have hj (y) : f (σ y) = b ↔ ∀ j < n, l j (σ y) = b := by
        have := not_congr (he (σ y))
        simpa [not_exists] using this
      have hja := (hj a).mp ha
      rw [hj]
      constructor
      · intro h i hi
        obtain ⟨j,hj',heq⟩ := (mem_filter.mp hi).2
        exact (heq x).mp ((h _ hj').trans (hja _ hj').symm)
      · intro h j hj'
        rw [← hja j hj']
        rcases (show Literal (l j) from hl j) with ⟨d,hd⟩|⟨q,d,hd⟩
        · rw [hd]
        · rcases hσ q with ⟨v,hv⟩|⟨i,hi⟩
          · simp only [hd,hv]
          · have hm : i ∈ s := mem_filter.mpr ⟨mem_univ _,j,hj',fun y => by
              simp only [hd,hi]; cases d <;> simp⟩
            simp only [hd,hi,h i hm]
    by_cases hs : s.card ≤ r
    · refine ⟨fun x => f (σ x),fun x hx => ⟨s,hs,fun y hy => (hc y).mpr (fun i hi =>
        (hy _ hi).trans ((hc x).mp hx i hi))⟩,?_⟩
      simp [fair]
    · refine ⟨fun _ => !b,fun x hx => by simp at hx,?_⟩
      have ee (x) : (!b) ≠ f (σ x) ↔ f (σ x) = b := by cases b <;> simp
      simp only [ee,hc,cylinder]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · push Not at ha
    refine ⟨fun x => f (σ x),fun x hx => False.elim (ha x hx),?_⟩
    simp [fair]

theorem trim [Fintype ι] [DecidableEq ι] {σ : (ι → Bool) → Tape} (hσ : Coding σ)
    {w k : ℕ} {b : Bool} {f : Predicate} (hf : Shape w (k+2) b f) (r : ℕ) :
    ∃ g : TestFn ι, Thin w r k b g ∧
      fair (fun x => ind (g x ≠ f (σ x))) ≤ (w:ℝ)^(k+1) * (1/2)^r := by
  induction k generalizing b f with
  | zero =>
    obtain ⟨n,hn,l,hl,he⟩ := hf
    choose g hg hp using fun i : Fin n => single_gate hσ (hl i) r
    let G : TestFn ι := fun x => if ∃ i, g i x = b then b else !b
    have h (x) : G x = b ↔ ∃ i, g i x = b := by simp [G]
    refine ⟨G,?_,?_⟩
    · change Cert r b G
      intro x hx
      obtain ⟨i,hi⟩ := (h x).mp hx
      obtain ⟨s,hs,hh⟩ := hg i x hi
      exact ⟨s,hs,fun y hy => (h y).mpr ⟨i,hh y hy⟩⟩
    · rw [pow_one]
      apply fair_union hn (fun i x => g i x ≠ l i (σ x)) _ _ (by positivity) hp
      intro x
      contrapose!
      intro heq
      have eq : G x = b ↔ f (σ x) = b := by rw [h,he]; simp only [heq]; exact ⟨fun ⟨i,hi⟩ => ⟨i,i.isLt,hi⟩,fun ⟨i,hi,hh⟩ => ⟨⟨i,hi⟩,hh⟩⟩
      revert eq; cases b <;> simp
  | succ k ih =>
    obtain ⟨n,hn,l,hl,he⟩ := hf
    choose g hg hp using fun i : Fin n => ih (hl i)
    let G : TestFn ι := fun x => if ∃ i, g i x = b then b else !b
    have h (x) : G x = b ↔ ∃ i, g i x = b := by simp [G]
    refine ⟨G,⟨n,hn,g,hg,h⟩,?_⟩
    rw [pow_succ',mul_assoc]
    apply fair_union hn (fun i x => g i x ≠ l i (σ x)) _ _ (by positivity) hp
    intro x
    contrapose!
    intro heq
    have eq : G x = b ↔ f (σ x) = b := by rw [h,he]; simp only [heq]; exact ⟨fun ⟨i,hi⟩ => ⟨i,i.isLt,hi⟩,fun ⟨i,hi,hh⟩ => ⟨⟨i,hi⟩,hh⟩⟩
    revert eq; cases b <;> simp

#print axioms trim
end Oracle.PH.Depth
end
