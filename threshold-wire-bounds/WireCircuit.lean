import WireCharge

/-! Real threshold layers with arbitrary fanout. The last layer is bounded
only by its weighted Hamming sensitivity, allowing arbitrary truth tables. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : ℕ}

abbrev Word (b : ℕ) := Cube (Fin b)
def dist (x y : Word b) := ∑ i, ind (x i ≠ y i)

def load (g : K → Gate J) (j : J) := ∑ k, ind (j ∈ (g k).inputs)

def Layers (b : ℕ) (W : ℝ) : ℕ → (J : Type) → [Fintype J] →
    (Cube J → Word b) → (J → ℝ) → Prop
  | 0, J, _, F, s => ∀ x y, dist (F x) (F y) ≤ ∑ j, s j * ind (x j ≠ y j)
  | n+1, J, _, F, s => ∃ (K : Type) (_ : Fintype K) (g : K → Gate J) (f : Cube K → Word b) (v : K → ℝ),
      (Fintype.card K:ℝ) ≤ W ∧ (∀ k, 0 ≤ v k) ∧ (∑ k, v k) ≤ W ∧
      (∀ j, load g j ≤ s j) ∧ F = (fun x => f (fun k => (g k).eval x)) ∧ Layers b W n K f v

structure Pin (I : Type) where
  src : Option I
  fn : Bool → Bool

def Pin.eval (p : Pin I) (x : Cube I) := p.fn ((p.src.map x).getD false)
def constPin (a : Bool) : Pin I := ⟨none,fun _ => a⟩
def inputs (p : J → Pin I) (x : Cube I) := fun j => (p j).eval x

def active (A : Finset I) (p : J → Pin I) (s : J → ℝ) (R : ℝ) : Prop :=
  (∀ j i, (p j).src = some i → i ∈ A) ∧ ∀ i, (∑ j, s j * ind ((p j).src = some i)) ≤ R

def Pin.coef (p : Pin I) (i : I) : ℝ :=
  if p.src = some i then (bit (p.fn true) - bit (p.fn false))/2 else 0

def Pin.bias (p : Pin I) : ℝ := match p.src with
  | none => bit (p.fn false)
  | some _ => (bit (p.fn true) + bit (p.fn false))/2

lemma Pin.linear (p : Pin I) (x : Cube I) : bit (p.eval x) = p.bias + lin p.coef x := by
  cases p with
  | mk src fn =>
    cases src with
    | none => simp [eval, bias, lin, coef]
    | some i =>
      simp [eval, bias, lin, coef, ite_mul]
      cases h : x i <;> simp [bit] <;> ring

def Gate.plug (g : Gate J) (p : J → Pin I) : Gate I :=
  ⟨fun i => ∑ j, g.w j * (p j).coef i, g.θ - ∑ j, g.w j * (p j).bias⟩

lemma Gate.plug_eval (g : Gate J) (p : J → Pin I) (x : Cube I) :
    (g.plug p).eval x = g.eval (Wire.inputs p x) := by
  simp only [eval, plug, lin, Wire.inputs, Pin.linear, mul_add, sum_add_distrib]
  congr 1
  simp only [lin, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]; ring

lemma Gate.plug_mem (g : Gate J) (p : J → Pin I) (i : I) (hi : i ∈ (g.plug p).inputs) :
    ∃ j ∈ g.inputs, (p j).src = some i := by
  by_contra! he
  apply (mem_filter.mp hi).2
  apply sum_eq_zero; intro j _
  by_cases h : g.w j = 0
  · rw [h,zero_mul]
  simp [Pin.coef, he j (by simp [Gate.inputs,h])]

lemma plug_reads {A : Finset I} {p : J → Pin I} {s : J → ℝ} {R : ℝ} (hp : active A p s R)
    (g : K → Gate J) (hg : ∀ j, load g j ≤ s j) :
    Reads (fun k => ((g k).plug p).inputs) R ∧
      (∑ k, (((g k).plug p).inputs.card:ℝ)) ≤ A.card * R := by
  have a (i : I) : (∑ k, ind (i ∈ ((g k).plug p).inputs)) ≤ R := by
    calc
      _ ≤ ∑ k, ∑ j, ind (j ∈ (g k).inputs) * ind ((p j).src = some i) := by
        apply sum_le_sum; intro k _
        have nn (j : J) (_ : j ∈ univ) := mul_nonneg (ind_nonneg (j ∈ (g k).inputs))
          (ind_nonneg ((p j).src = some i))
        by_cases h : i ∈ ((g k).plug p).inputs
        · obtain ⟨j,hj,hj'⟩ := (g k).plug_mem p i h
          apply le_trans _ (single_le_sum nn (mem_univ j)); simp [ind,h,hj,hj']
        · rw [ind, ite_eq_right h]; exact sum_nonneg nn
      _ ≤ _ := by
        rw [sum_comm]; simp_rw [← sum_mul]
        exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hg j) (ind_nonneg _)).trans (hp.2 i)
  refine ⟨fun i => by rw [← sum_ind]; exact a i, ?_⟩
  have eq (k : K) : (((g k).plug p).inputs.card:ℝ) = ∑ i ∈ A, ind (i ∈ ((g k).plug p).inputs) := by
    rw [sum_ind]; congr 2; ext i; rw [mem_filter]; refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    obtain ⟨j,_,hj⟩ := (g k).plug_mem p i h; exact hp.1 j i hj
  simp_rw [eq]; rw [sum_comm]; simpa using sum_le_sum (s:=A) (fun i _ => a i)

lemma Gate.frozen (g : Gate I) {S : Finset I} {x y : Cube I}
    (h : ∀ i ∉ S, x i = y i) (t : ℝ) : g.flex t S x ↔ g.flex t S y := by
  rw [flex, flex, g.fixed_eq (S:=S) (x:=x) (y:=y) fun i _ => h i]

lemma Gate.simple (g : Gate I) (S : Finset I) (z : Cube I) (t : ℝ) (u : ℝ) (hu : 0 < u) :
    ∃ (D : Finset I) (p : Pin I), D ⊆ S ∧
      u * D.card ≤ min 1 (u * (g.inputs ∩ S).card) * ind (g.hard t S z) ∧
      (∀ i, p.src = some i → g.flex t S z) ∧
      (D ≠ ∅ → p.src = none ∧ g.inputs ∩ S ⊆ D) ∧
      ∀ x, (∀ i ∉ S, x i = z i) → (∀ i ∈ D, x i = z i) →
        g.eval x ≠ p.eval x → 1 ≤ min 1 (u * (g.inputs ∩ S).card) * ind (g.hard t S x) + ind (g.error t S x) := by
  have nn (x : Cube I) := mul_nonneg (show 0 ≤ min 1 (u * (g.inputs ∩ S).card) by positivity)
    (ind_nonneg (g.hard t S x))
  have solve (x : Cube I) (h : g.error t S x) :
      1 ≤ min 1 (u * (g.inputs ∩ S).card) * ind (g.hard t S x) + ind (g.error t S x) := by
    rw [show ind (g.error t S x) = 1 by simp [ind,h]]; linarith [nn x]
  by_cases hf : g.flex t S z
  · by_cases hh : g.hard t S z
    · by_cases big : 1 ≤ u * (g.inputs ∩ S).card
      · refine ⟨∅, constPin false, empty_subset _, by simpa using nn z, fun _ _ => hf, by simp, ?_⟩
        intro x hx _ _
        have h : g.hard t S x := by
          intro i hi; obtain ⟨a,ha⟩ := hh i hi; exact ⟨a, ((g.child i a).frozen hx t).mpr ha⟩
        rw [min_eq_left big, show ind (g.hard t S x) = 1 by simp [ind,h]]
        linarith [ind_nonneg (g.error t S x)]
      · refine ⟨g.inputs ∩ S, constPin (g.eval z), inter_subset_right,
          by simp [ind, hh, min_eq_right (not_le.mp big).le], fun _ _ => hf, fun _ => ⟨rfl,Subset.rfl⟩, ?_⟩
        intro x hx hd ne; exfalso; apply ne
        change g.eval x = g.eval z
        unfold eval; rw [lin_congr (w:=g.w) (x:=x) (y:=z) (by
          intro i hi; by_cases e : i ∈ S
          · exact hd i (mem_inter.mpr ⟨by simp [inputs,hi],e⟩)
          exact hx i e)]
    · unfold hard at hh; push Not at hh
      obtain ⟨i,_,h⟩ := hh
      refine ⟨∅, ⟨some i,fun a => sign ((g.child i a).fixed S z)⟩, empty_subset _,
        by simpa using nn z, fun _ _ => hf, by simp, ?_⟩
      intro x hx _ ne; apply solve; right; refine ⟨i,?_⟩
      by_contra hn; apply ne
      rw [← g.child_eval i x, (g.child i (x i)).predict t S x (mt ((g.child i (x i)).frozen hx t).mp (h _)) hn,
        (g.child i (x i)).fixed_eq (S:=S) (x:=x) (y:=z) (fun k _ => hx k)]
      rfl
  · refine ⟨∅, constPin (sign (g.fixed S z)), empty_subset _, by simpa using nn z, by simp [constPin], ?_, ?_⟩
    · simp
    intro x hx _ ne; apply solve; left; by_contra hn; apply ne
    rw [g.predict t S x (mt (g.frozen hx t).mp hf) hn,
      g.fixed_eq (S:=S) (x:=x) (y:=z) (fun k _ => hx k)]
    rfl

def Pin.restrict (p : Pin I) (T : Finset I) (z : Cube I) : Pin I :=
  if ∃ i ∈ T, p.src = some i then p else constPin (p.eval z)

lemma Pin.restrict_eval (p : Pin I) (T : Finset I) (z x : Cube I) :
    (p.restrict T z).eval x = p.eval (fill T z x) := by
  cases p with
  | mk src fn =>
    cases src with
    | none => simp [restrict, eval, constPin]
    | some i => by_cases hi : i ∈ T <;> simp [restrict, eval, constPin, hi, fill]

def traffic (p : J → Pin I) (s : J → ℝ) (i : I) := ∑ j, s j * ind ((p j).src = some i)
lemma traffic_sum (p : J → Pin I) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j)
    (A : Finset I) (f : J → Prop) (hf : ∀ j i, (p j).src = some i → f j) :
    ∑ i ∈ A, traffic p s i ≤ ∑ j, s j * ind (f j) := by
  unfold traffic; rw [sum_comm]
  apply sum_le_sum; intro j _
  rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (hs j)
  cases h : (p j).src with
  | none => simp [ind]; split <;> norm_num
  | some k => simp [ind,hf j k h]; split <;> norm_num

lemma restrict_active (p : J → Pin I) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j)
    (C : ℝ) (hc : 0 < C) (T : Finset I) (z : Cube I)
    (h : ∀ i ∈ T, traffic p (fun j => min C (s j)) i < C) :
    active T (fun j => (p j).restrict T z) s C := by
  have a (j : J) (i : I) (hi : ((p j).restrict T z).src = some i) :
      i ∈ T ∧ (p j).src = some i := by
    unfold Pin.restrict at hi; split at hi
    · rename_i he; obtain ⟨k,hk,he⟩ := he; grind
    simp [constPin] at hi
  refine ⟨fun j i hi => (a j i hi).1, ?_⟩
  intro i; by_cases hi : i ∈ T
  · apply le_trans _ (h i hi).le
    apply sum_le_sum; intro j _
    have nn (k : J) (_ : k ∈ univ) := mul_nonneg (le_min hc.le (hs k)) (ind_nonneg ((p k).src = some i))
    by_cases hj : ((p j).restrict T z).src = some i
    · have hh := (single_le_sum nn (mem_univ j)).trans_lt (h i hi)
      have he := (a j i hj).2
      simp [ind, he] at hh
      simp [ind, hj, he, min_eq_right hh.le]
    · rw [ind, ite_eq_right hj, mul_zero]; exact nn j (mem_univ j)
  · have z0 (j : J) : ((p j).restrict T z).src ≠ some i := fun hj => hi (a j i hj).1
    simp [ind,z0,hc.le]

lemma sum_overloaded (A : Finset I) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (C : ℝ) :
    C * (A.filter (fun i => C ≤ f i)).card ≤ ∑ i ∈ A, f i := by
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum (fun i hi => (mem_filter.mp hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hf i)

def prices (s : J → ℝ) (u C : ℝ) (j : J) := (u/C) * min C (s j)

lemma simplify_layer (g : J → Gate I) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j)
    (A S : Finset I) (z : Cube I) (t u C : ℝ) (hu : 0 < u) (hc : 0 < C) :
    ∃ T ⊆ A ∩ S, u * (((A ∩ S).card:ℝ) - T.card) ≤ cost g t u (prices s u C) S z ∧
      ∀ y : Cube I, ∃ p : J → Pin I, active T p s C ∧
        ∀ x : Cube I, let a := fill T (fill S z y) x
          (∑ j, ind ((g j).eval a ≠ (p j).eval x)) ≤ cost g t u (prices s u C) S a := by
  choose D q hd hb hp hn hex using fun j => (g j).simple S z t u hu
  let v := fun j => min C (s j)
  let B := (A ∩ S).filter fun i => C ≤ traffic q v i
  let U := univ.biUnion D
  let T := SDiff.sdiff (A ∩ S) (U ∪ B)
  have ts : T ⊆ A ∩ S := sdiff_subset
  have vn (j : J) : 0 ≤ v j := le_min hc.le (hs j)
  have tc (i : I) (hi : i ∈ T) : traffic q v i < C := by
    exact not_le.mp fun h => (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨ts hi,h⟩))
  refine ⟨T,ts,?_,?_⟩
  · have hB : C * B.card ≤ ∑ j, v j * ind ((g j).flex t S z) :=
      (sum_overloaded _ _ (fun _ => sum_nonneg fun j _ => mul_nonneg (vn j) (ind_nonneg _)) _).trans
        (traffic_sum q v vn _ _ hp)
    have hU : U.card ≤ ∑ j, (D j).card := card_biUnion_le
    have he : ((A ∩ S).card:ℝ) - T.card ≤ (∑ j, ((D j).card:ℝ)) + B.card := by
      have a := card_union_le U B
      have b := card_le_card (show A ∩ S ⊆ T ∪ (U ∪ B) by unfold T; grind)
      have d := card_union_le T (U ∪ B)
      rw [sub_le_iff_le_add]; exact_mod_cast (show (A ∩ S).card ≤ (∑ j, (D j).card) + B.card + T.card by omega)
    have mb := mul_le_mul_of_nonneg_left hB (div_nonneg hu.le hc.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at mb
    have md := sum_le_sum (s:=univ) fun j _ => hb j
    rw [← mul_sum] at md
    unfold cost Gate.charge prices
    simp only [sum_add_distrib, one_mul, mul_assoc (u/C), ← mul_sum]
    apply (mul_le_mul_of_nonneg_left he hu.le).trans
    rw [mul_add]
    exact le_add_of_le_of_nonneg (add_le_add md mb) (sum_nonneg fun _ _ => ind_nonneg _)
  intro y
  let r := fill S z y
  let p := fun j => if D j = ∅ then (q j).restrict T r else constPin ((g j).eval r)
  have act := restrict_active q s hs C hc T r tc
  have eq (j : J) : (p j).src = ((q j).restrict T r).src := by
    unfold p; split
    · rfl
    rename_i e; simp [Pin.restrict, (hn j e).1, constPin]
  refine ⟨p, ⟨by simp only [eq]; exact act.1, by simp only [eq]; exact act.2⟩, ?_⟩
  intro x a
  apply sum_le_sum; intro j _
  have vn' : 0 ≤ prices s u C j := mul_nonneg (div_nonneg hu.le hc.le) (vn j)
  have h0 : 0 ≤ (g j).charge t u (prices s u C j) 1 S a := by
    unfold Gate.charge
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (ind_nonneg _))
      (mul_nonneg vn' (ind_nonneg _))) (mul_nonneg zero_le_one (ind_nonneg _))
  by_cases e : (g j).eval a = (p j).eval x
  · simpa [ind,e] using h0
  rw [ind, ite_eq_left e]
  by_cases d : D j = ∅
  · have ne : (g j).eval a ≠ (q j).eval a := by simpa [p,d, Pin.restrict_eval, a,r] using e
    have h := hex j a (fun i hi => by
      have h' : i ∉ T := fun h => hi (mem_inter.mp (ts h)).2
      simp [a,fill,h',hi]) (by simp [d]) ne
    unfold Gate.charge; rw [one_mul]
    linarith only [h,mul_nonneg vn' (ind_nonneg ((g j).flex t S a))]
  · exfalso; apply e
    have hh : (g j).eval a = (g j).eval r := by
      unfold Gate.eval; congr 2; apply lin_congr; intro i hi
      have hi' : i ∉ T := by
        intro ht
        have m := (hn j d).2 (mem_inter.mpr ⟨by simp [Gate.inputs,hi],(mem_inter.mp (ts ht)).2⟩)
        exact (mem_sdiff.mp ht).2 (mem_union_left _ (mem_biUnion.mpr ⟨j,mem_univ _,m⟩))
      exact ite_eq_right hi'
    rw [hh]; simp [p,d,constPin,Pin.eval]

#print axioms simplify_layer
#print axioms Gate.simple
#print axioms plug_reads
end Wire
