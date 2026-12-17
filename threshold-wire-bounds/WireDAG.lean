import WireInduction

/-! Gates can use any earlier result. Unused and constant internal nodes can be
omitted (biases absorb constants); unary output projections are free taps. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J : Type} [Fintype I] [Fintype J] {b : ℕ}

structure Last (I : Type) (b : ℕ) (J : Type) where
  fan : J → Finset I
  fn : J → Cube I → Bool
  localFn : ∀ j x y, (∀ i ∈ fan j, x i = y i) → fn j x = fn j y
  tap : Fin b → J
  polarity : Fin b → Bool → Bool

def Last.eval (l : Last I b J) (x : Cube I) : Word b := fun i => l.polarity i (l.fn (l.tap i) x)
/-- Constants and signed projections need no gate. Every actual output gate is
charged once per input, independently of how many times it is tapped. -/
def Last.wires (l : Last I b J) : ℝ :=
  ∑ j, ((if (l.fan j).card ≤ 1 then 0 else (l.fan j).card : ℕ):ℝ)

def extendGates (g : J → Gate I) (x : Cube I) : Cube (I ⊕ J) := Sum.elim x (fun j => (g j).eval x)

/-- `d` internal rounds plus one arbitrary output round. Width may vary freely.
Direct access to all previous rounds represents skip wires without padding. -/
def DAG (b : ℕ) : ℕ → (I : Type) → [Fintype I] → (Cube I → Word b) → ℝ → Prop
  | 0, I, _, F, w => ∃ (J : Type) (_ : Fintype J) (l : Last I b J),
      F = l.eval ∧ Fintype.card J ≤ b ∧ l.wires ≤ w
  | d+1, I, _, F, w => ∃ (J : Type) (_ : Fintype J) (g : J → Gate I) (f : Cube (I ⊕ J) → Word b) (r : ℝ),
      (∀ j, (g j).inputs.Nonempty) ∧ 0 ≤ r ∧ (∑ j, ((g j).inputs.card:ℝ)) + r ≤ w ∧
      F = (fun x => f (extendGates g x)) ∧ DAG b d (I ⊕ J) f r

def complete (A : Finset (Fin b)) (w : Word b) (a : Bool) : Word b := fun i => if i ∈ A then a else w i

def idGate (i : I) : Gate I := ⟨fun j => if i=j then 1 else 0,0⟩
lemma idGate_eval (i : I) (x : Cube I) : (idGate i).eval x = x i := by
  simp [Gate.eval,idGate,lin,ite_mul,sign]; cases x i <;> norm_num [bit]
lemma load_total (g : J → Gate I) : ∑ i, load g i = ∑ j, ((g j).inputs.card:ℝ) := by
  unfold load; rw [sum_comm]; simp_rw [sum_ind]; simp

lemma compile_last (l : Last I b J) (H : ℝ) (hh : 1 ≤ H) (hj : Fintype.card J ≤ b) :
    ∃ (A : Finset (Fin b)) (U : Finset (Word b)) (s : I → ℝ),
      (U.card:ℝ) ≤ exp (b/H) ∧ (∀ x, ∃ u ∈ U, ∀ i ∈ A, l.eval x i = u i) ∧
      (∀ i, 0 ≤ s i) ∧ (∑ i, s i) ≤ H * (b + l.wires) ∧
      ∀ x y a, dist (complete A (l.eval x) a) (complete A (l.eval y) a) ≤ ∑ i, s i * ind (x i ≠ y i) := by
  let n := fun j => ∑ i, ind (l.tap i = j)
  have total : ∑ j, n j = b := by unfold n; rw [sum_comm]; simp [ind]
  let heavy := univ.filter fun j => H ≤ n j
  let A := univ.filter fun i => l.tap i ∈ heavy
  let make := fun x : Cube (↥heavy) => fun i => if h : l.tap i ∈ heavy then l.polarity i (x ⟨_,h⟩) else false
  let U := univ.image make
  let v := fun j => if j ∈ heavy then 0 else n j
  let s := fun k => ∑ j, v j * ind (k ∈ l.fan j)
  have nn (j : J) : 0 ≤ n j := sum_nonneg fun _ _ => ind_nonneg _
  have vn (j : J) : 0 ≤ v j := by unfold v; split; exact le_rfl; exact nn j
  refine ⟨A,U,s,?_,?_,fun k => sum_nonneg fun j _ => mul_nonneg (vn j) (ind_nonneg _),?_,?_⟩
  · have h1 : H * (heavy.card:ℝ) ≤ b := (sum_overloaded univ n nn H).trans total.le
    have h2 : (heavy.card:ℝ) ≤ b/H := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have h3 : U.card ≤ 2^heavy.card := by simpa [Cube] using (card_image_le (s:=univ) (f:=make))
    apply le_trans (Nat.cast_le.mpr h3)
    push_cast
    apply le_trans _ (exp_le_exp.mpr h2)
    rw [← mul_one (heavy.card:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  · intro x; refine ⟨make (fun j => l.fn j.val x),?_,?_⟩
    · unfold U; exact mem_image.mpr ⟨(fun j : ↥heavy => l.fn j.val x),mem_univ _,rfl⟩
    intro i hi; simp [Last.eval,make,(mem_filter.mp hi).2]
  · unfold s; rw [sum_comm]; simp_rw [← mul_sum,sum_ind]; simp only [filter_mem_eq_inter,univ_inter]
    calc
      _ ≤ ∑ j, H * (1 + ((if (l.fan j).card ≤ 1 then 0 else (l.fan j).card : ℕ):ℝ)) := by
        apply sum_le_sum; intro j _
        have h : v j ≤ H := by unfold v; simp only [heavy,mem_filter,mem_univ,true_and]; split <;> linarith
        have bound : (l.fan j).card ≤ 1 + (if (l.fan j).card ≤ 1 then 0 else (l.fan j).card) := by
          split <;> omega
        exact mul_le_mul h (by exact_mod_cast bound) (by positivity) (by linarith)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
        exact mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hj) le_rfl) (by linarith)
  intro x y a
  let d := fun j => ∑ i, ind (i ∈ l.fan j) * ind (x i ≠ y i)
  have nn' (j : J) : 0 ≤ d j := sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
  calc
    _ ≤ ∑ i, (if l.tap i ∈ heavy then 0 else d (l.tap i)) := by
      apply sum_le_sum; intro i _
      by_cases h : l.tap i ∈ heavy
      · simp [complete,A,h,ind]
      simp only [complete,A,mem_filter,mem_univ,true_and,h,↓reduceIte]
      by_cases he : l.eval x i = l.eval y i
      · simpa [ind,he] using nn' (l.tap i)
      have hn : ¬∀ k ∈ l.fan (l.tap i), x k = y k := fun h => he (congrArg _ (l.localFn _ _ _ h))
      push Not at hn; obtain ⟨k,hk,hne⟩ := hn
      apply le_trans _ (single_le_sum (s:=univ) (fun k _ => mul_nonneg (ind_nonneg (k ∈ l.fan (l.tap i)))
        (ind_nonneg (x k ≠ y k))) (mem_univ k)); simp [ind,he,hk,hne]
    _ = ∑ j, v j * d j := by
      have e (j : J) : v j * d j = ∑ i, ind (l.tap i = j) * (if j ∈ heavy then 0 else d j) := by
        rw [← sum_mul]; unfold v n; split <;> simp
      simp_rw [e]; rw [sum_comm]; simp only [ind,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
    _ = _ := by unfold s d; simp_rw [sum_mul,mul_sum,mul_assoc]; rw [sum_comm]

lemma compile (d : ℕ) (F : Cube I → Word b) {w H W : ℝ} (hh : 1 ≤ H)
    (hW : H * (Fintype.card I + b + w) ≤ W) (net : DAG b d I F w) :
    ∃ (A : Finset (Fin b)) (U : Finset (Word b)) (s : I → ℝ),
      (U.card:ℝ) ≤ exp (b/H) ∧ (∀ x, ∃ u ∈ U, ∀ i ∈ A, F x i = u i) ∧
      (∀ i, 0 ≤ s i) ∧ (∑ i, s i) ≤ W ∧
      ∀ a, Layers b W d I (fun x => complete A (F x) a) s := by
  induction d generalizing I w with
  | zero =>
    rw [DAG] at net; obtain ⟨J,_,l,rfl,hj,hw⟩ := net
    obtain ⟨A,U,s,u,c,n,r,e⟩ := compile_last l H hh hj
    refine ⟨A,U,s,u,c,n,r.trans (le_trans ?_ hW),fun a => ?_⟩
    · exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]) (by linarith)
    rw [Layers]; exact fun x y => e x y a
  | succ d ih =>
    rw [DAG] at net; obtain ⟨J,_,g,f,r,pos,hr,hw,rfl,rest⟩ := net
    let G : I ⊕ J → Gate I := Sum.elim idGate g
    have card : (Fintype.card J:ℝ) ≤ ∑ j, ((g j).inputs.card:ℝ) := by
      simpa using sum_le_sum (s:=univ) (fun j _ => (show (1:ℝ) ≤ (g j).inputs.card by exact_mod_cast card_pos.mpr (pos j)))
    have h : H * ((Fintype.card (I ⊕ J):ℝ) + b + r) ≤ W := by
      apply le_trans _ hW; apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [Fintype.card_sum,Nat.cast_add]; linarith
    obtain ⟨A,U,s,u,c,n,total,t⟩ := ih f h rest
    have l : (Fintype.card I:ℝ) + w ≤ W := by
      have a := Nat.cast_nonneg (α:=ℝ) (Fintype.card I)
      have b0 := Nat.cast_nonneg (α:=ℝ) b
      linarith [le_mul_of_one_le_left (show 0 ≤ (Fintype.card I:ℝ)+b+w by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card J)]) hh]
    refine ⟨A,U,load G,u,fun x => c _,fun _ => sum_nonneg fun _ _ => ind_nonneg _,?_,?_⟩
    · rw [load_total,Fintype.sum_sum_type]
      have eq (i : I) : (G (.inl i)).inputs = {i} := by ext; simp [Gate.inputs,G,idGate,eq_comm]
      simp only [eq,card_singleton,Nat.cast_one,sum_const,card_univ,nsmul_eq_mul,mul_one]
      change (Fintype.card I:ℝ) + (∑ j, ((g j).inputs.card:ℝ)) ≤ W
      linarith
    intro a; rw [Layers]
    refine ⟨I ⊕ J, inferInstance, G, fun y => complete A (f y) a, s, ?_,n,total,fun _ => le_rfl,?_,t a⟩
    · rw [Fintype.card_sum,Nat.cast_add]; linarith
    funext x; have eq : extendGates g x = fun j => (G j).eval x := by
      funext j; cases j <;> simp [extendGates,G,idGate_eval]
    dsimp only; rw [eq]

#print axioms compile
end Wire
