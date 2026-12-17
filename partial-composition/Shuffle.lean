module
public import SparseTransfer
@[expose] public section
namespace PartialComposition.Secret
open Finset
open scoped Classical
noncomputable section
variable {R I : Type} [Fintype R] [Fintype I]

def Codes (x : Cube I) (y : R → Option I) :=
  (∀ i,(∃ j,y j=some i) ↔ x i=true) ∧ (∀ i j j',y j=some i → y j'=some i → j=j')

theorem pack (x : Cube I) (h : weight x≤Fintype.card R) : ∃ y : R → Option I,Codes x y := by
  have v : Fintype.card {i // x i=true}≤Fintype.card R := by
    simpa [Fintype.card_subtype,weight] using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le v
  let y := fun j => if l : ∃ i,e i=j then some l.choose.val else none
  have m (i : I) (j : R) : y j=some i ↔ ∃ a : {i // x i=true},e a=j ∧ a.val=i := by
    unfold y; split
    · rename_i l; rw [Option.some.injEq]
      exact ⟨fun h => ⟨_,l.choose_spec,h⟩,fun ⟨a,t,u⟩ => by rw [e.injective (l.choose_spec.trans t.symm),u]⟩
    · rename_i l; exact ⟨by simp,fun ⟨a,t,_⟩ => (l ⟨a,t⟩).elim⟩
  refine ⟨y,fun i => ?_,fun i j k u w => ?_⟩
  · simp only [m]; constructor
    · rintro ⟨j,a,_,rfl⟩; exact a.property
    · exact fun g => ⟨_,⟨i,g⟩,rfl,rfl⟩
  · obtain ⟨a,rfl,r⟩ := (m i j).mp u; obtain ⟨b,rfl,s⟩ := (m i k).mp w
    rw [show a=b from Subtype.ext (r.trans s.symm)]

omit [Fintype I] [Fintype R] in
theorem Codes.permute {x : Cube I} {y : R → Option I} (h : Codes x y) (σ : Equiv.Perm R) :
    Codes x (y ∘ σ) := by
  refine ⟨fun i => ?_,fun i j k u v => σ.injective (h.2 i _ _ u v)⟩
  rw [← h.1 i]; exact ⟨fun ⟨j,e⟩ => ⟨σ j,e⟩,fun ⟨j,e⟩ => ⟨σ.symm j,by simp [e]⟩⟩

theorem linear_stat (f : Option I → ℝ) : ∃ p,Deg (ordinary I).coord 1 p ∧
    ∀ x (y : R → Option I),Codes x y → p x=∑ j,f (y j) := by
  let q := fun i => f (some i)-f none
  let H := fun i (x : Cube I) => if x i then q i else 0
  have e (i) : Deg (ordinary I).coord 1 (H i) := by
    convert (Deg.constant (d:=1) (q i/2)).add ((Deg.var (x:=(ordinary I).coord) i).smul (q i/2)) using 1
    funext x; unfold H; change _=_+_*sgn (x i); cases x i <;> simp [sgn]
  refine ⟨_,(Deg.constant (∑ _ : R,f none)).add (Deg.sum univ H (fun i _ => e i)),?_⟩
  intro x y l
  have u (i) : H i x=∑ j,if y j=some i then q i else 0 := by
    by_cases v : x i=true
    · obtain ⟨j,a⟩ := (l.1 i).mpr v
      rw [sum_eq_single j]
      · simp [H,v,a]
      · intro t _ h; exact ite_eq_right (fun b => h (l.2 i t j b a))
      · simp
    · have z (j) : y j≠some i := fun b => v ((l.1 i).mp ⟨j,b⟩)
      simp [H,v,z]
  simp only [u]; rw [sum_comm,← sum_add_distrib]; apply sum_congr rfl; intro j _
  cases y j <;> simp [q]

def orbit (S : Finset R) (f : R → Option I → ℝ) (y : R → Option I) :=
  ∑ σ : Equiv.Perm R,∏ i ∈ S,f i (y (σ i))

omit [Fintype I] in
theorem orbit_step (S : Finset R) (i : R) (l : i ∉ S) (f : R → Option I → ℝ) (y : R → Option I) :
    orbit S f y*(∑ j,f i (y j))=
      (∑ j ∈ S,orbit S (Function.update f j (fun z => f j z*f i z)) y)+
      ((Fintype.card R-S.card:ℕ):ℝ)*orbit (insert i S) f y := by
  let v := fun j => ∑ σ : Equiv.Perm R,(∏ k ∈ S,f k (y (σ k)))*f i (y (σ j))
  have e : orbit S f y*(∑ j,f i (y j))=∑ j,v j := by
    unfold orbit v; rw [sum_mul,sum_comm (s:=univ) (t:=univ) (f:=fun j (σ : Equiv.Perm R) =>
      (∏ k ∈ S,f k (y (σ k)))*f i (y (σ j)))]
    apply sum_congr rfl; intro σ _; rw [← mul_sum,Equiv.sum_comp σ (fun j => f i (y j))]
  have a (j) (q : j ∈ S) : v j=orbit S (Function.update f j (fun z => f j z*f i z)) y := by
    apply sum_congr rfl; intro σ _
    rw [← prod_erase_mul _ (fun k => f k (y (σ k))) q,
      ← prod_erase_mul _ (fun k => Function.update f j (fun z => f j z*f i z) k (y (σ k))) q,
      Function.update_self,mul_assoc]
    congr 1; apply prod_congr rfl; intro k t; rw [Function.update_of_ne (mem_erase.mp t).1]
  have b (j) (q : j ∉ S) : v j=orbit (insert i S) f y := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)); intro σ
    rw [prod_insert l,mul_comm]
    change _ = f i (y (σ (Equiv.swap i j i))) * ∏ k ∈ S,f k (y (σ (Equiv.swap i j k)))
    rw [Equiv.swap_apply_left]
    congr 1; apply prod_congr rfl; intro k t
    rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
  rw [e,← sum_add_sum_compl S v]; congr 1
  · exact sum_congr rfl a
  · rw [sum_eq_card_nsmul (fun j t => b j (mem_compl.mp t)),card_compl,nsmul_eq_mul]

theorem orbit_degree (S : Finset R) (f : R → Option I → ℝ) :
    ∃ p,Deg (ordinary I).coord S.card p ∧ ∀ x y,Codes x y → p x=orbit S f y := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨_,Deg.constant (∑ _ : Equiv.Perm R,(1:ℝ)),by simp [orbit]⟩
  | @insert i S l ih =>
    obtain ⟨p,d,t⟩ := ih f
    obtain ⟨q,b,g⟩ := linear_stat (R:=R) (f i)
    choose P a h using fun j => ih (Function.update f j (fun z => f j z*f i z))
    let M := ((Fintype.card R-S.card:ℕ):ℝ)
    have m : M≠0 := by
      have e : S.card<Fintype.card R := card_lt_univ_of_notMem l
      unfold M; exact_mod_cast Nat.sub_ne_zero_of_lt e
    rw [card_insert_of_notMem l]
    refine ⟨_,((d.mul b).sub ((Deg.sum S P (fun j _ => a j)).mono (Nat.le_succ _))).div M,?_⟩
    intro x y e; simp only [t x y e,g x y e,fun j => h j x y e]
    rw [orbit_step S i l,add_sub_cancel_left]; exact mul_div_cancel_left₀ _ m

variable {K A B : Type} [Fintype K] [Fintype B] {D d : ℕ}

def shuffled (w : Option I → K → A) (μ : A → Cube B → ℝ)
    (p : Cube ((R × K) × B) → ℝ) (y : R → Option I) :=
  ∑ σ : Equiv.Perm R,uni (Equiv.Perm R)*
    mean (fun i : R × K => μ (w (y (σ i.1)) i.2)) (fun x => p (joint x))

theorem shuffle_degree (w : Option I → K → A) (μ : A → Cube B → ℝ)
    (e : ∀ a b f,Deg (ordinary B).coord D f → ∑ x,μ a x*f x=∑ x,μ b x*f x)
    (p : Cube ((R × K) × B) → ℝ) (h : Deg (ordinary _).coord d p) (l : 0<D) :
    ∃ q,Deg (ordinary I).coord (d/D) q ∧ ∀ x y,Codes x y → q x=shuffled w μ p y := by
  let H := fun (p : (R × K → Cube B) → ℝ) => ∃ q,Deg (ordinary I).coord (d/D) q ∧
    ∀ x (y : R → Option I),Codes x y → q x=∑ σ : Equiv.Perm R,uni (Equiv.Perm R)*
      mean (fun i : R × K => μ (w (y (σ i.1)) i.2)) p
  apply factor p h H
  · intro a b u v; obtain ⟨u,t,g⟩ := u; obtain ⟨v,s,k⟩ := v
    exact ⟨_,t.add s,fun x y h => by simp only [g x y h,k x y h,mean_add,mul_add,sum_add_distrib]⟩
  intro c n f z t
  let S := univ.filter fun i : R => D ≤ ∑ j : K,n (i,j)
  have k : S.card≤d/D := by
    rw [Nat.le_div_iff_mul_le l,← smul_eq_mul,← sum_const]; rw [Fintype.sum_prod_type] at z
    exact le_trans (sum_le_sum fun i h => (mem_filter.mp h).2)
      ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans z)
  let b := fun i (a : Option I) => ∏ j,∑ x,μ (w a j) x*f (i,j) x
  have r (i) (q : i ∉ S) (a : Option I) : b i a=b i none := by
    unfold S at q; simp only [mem_filter,mem_univ,true_and,not_le] at q
    apply prod_congr rfl; intro j _; apply e
    exact (t _).mono (le_trans (single_le_sum (s:=univ) (f:=fun j => n (i,j))
      (fun _ _ => Nat.zero_le _) (mem_univ j)) q.le)
  obtain ⟨u,a,g⟩ := orbit_degree S b
  refine ⟨_,(a.mono k).smul (uni (Equiv.Perm R)*c*(∏ i ∈ Sᶜ,b i none)),fun x y j => ?_⟩
  rw [g x y j,orbit,mul_sum]; apply sum_congr rfl; intro σ _
  rw [disjoint_mean,Fintype.prod_prod_type]
  change _=uni (Equiv.Perm R)*(c*∏ i,b i (y (σ i)))
  rw [← prod_mul_prod_compl S (fun i => b i (y (σ i)))]
  have m : ∏ i ∈ Sᶜ,b i (y (σ i))=∏ i ∈ Sᶜ,b i none :=
    prod_congr rfl fun i t => r i (mem_compl.mp t) _
  rw [m]; ring

#print axioms shuffle_degree
#print axioms orbit_degree
#print axioms pack
end
end PartialComposition.Secret
