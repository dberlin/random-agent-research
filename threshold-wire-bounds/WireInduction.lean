import WireCircuit

/-! Count all error descriptions on the whole remaining cube, not under any
conditional law about the correctness of a description. -/
noncomputable section
namespace Wire
open Finset Real
open scoped Classical BigOperators
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {b : ℕ}

lemma fill_chain {A T : Finset I} (h : T ⊆ A) (z y x : Cube I) :
    fill A z (fill T y x) = fill T (fill A z y) x := by
  funext i; by_cases hi : i ∈ T
  · simp [fill,hi,h hi]
  simp [fill,hi]

lemma fill_eq {A : Finset I} {z z' : Cube I} (h : ∀ i ∉ A, z i = z' i) (x : Cube I) :
    fill A z x = fill A z' x := by
  funext i; by_cases hi : i ∈ A <;> simp [fill,hi,h]

lemma expose {A T : Finset I} (h : T ⊆ A) (z : Cube I) (P : Cube I → Prop) {B : ℝ}
    (p : ∀ y, (𝔼 x, ind (P (fill T (fill A z y) x))) ≤ B) :
    (𝔼 x, ind (P (fill A z x))) ≤ B := by
  rw [← avg_fill T]
  apply expect_le univ_nonempty; intro y _; simp_rw [fill_chain h]; exact p y

lemma split_bad (S : Finset I) (P : Cube I → Prop) (f : Cube I → ℝ) (T B E : ℝ)
    (hb : 0 ≤ B) (he : (𝔼 x, ind (T < f x)) ≤ E)
    (h : ∀ z, f z ≤ T → (𝔼 x, ind (P (fill S z x) ∧ f (fill S z x) ≤ T)) ≤ B) :
    (𝔼 x, ind (P x)) ≤ E+B := by
  have pt (x : Cube I) : ind (P x) ≤ ind (T < f x) + ind (P x ∧ f x ≤ T) := by
    unfold ind; split_ifs <;> grind
  apply (expect_le_expect (s:=univ) fun x _ => pt x).trans
  rw [expect_add_distrib]; apply add_le_add he
  rw [← avg_fill S]
  apply expect_le univ_nonempty; intro y _
  by_cases hh : ∃ x, f (fill S y x) ≤ T
  · obtain ⟨x,hx⟩ := hh
    have a := h _ hx
    have eq (w : Cube I) : fill S (fill S y x) w = fill S y w := by
      funext i; by_cases h : i ∈ S <;> simp [fill,h]
    simp_rw [eq] at a; exact a
  · push Not at hh
    apply expect_le univ_nonempty; intro x _; simp [ind,not_le.mpr (hh x),hb]

lemma guesses (G : Cube I → Prop) (H : Finset J → Cube I → Prop) (t N B : ℝ)
    (ht : 0 ≤ t) (hb : 0 ≤ B) (hw : Fintype.card J * exp (-t) ≤ 1)
    (cover : ∀ x, G x → ∃ E, (E.card:ℝ) ≤ N ∧ H E x)
    (each : ∀ E, (𝔼 x, ind (H E x)) ≤ B) :
    (𝔼 x, ind (G x)) ≤ exp (1+t*N) * B := by
  let r := fun E : Finset J => ∏ _ ∈ E, exp (-t)
  have bound : (∑ E ∈ (univ : Finset J).powerset, r E) ≤ exp 1 := by
    unfold r; rw [← prod_one_add]
    apply (prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => show 1+exp (-t) ≤ exp (exp (-t)) by
      rw [add_comm]; exact add_one_le_exp _)).trans
    rw [← Real.exp_sum, sum_const, card_univ, nsmul_eq_mul]; exact exp_le_exp.mpr hw
  have point (x : Cube I) : ind (G x) ≤ exp (t*N) * ∑ E ∈ (univ : Finset J).powerset, r E * ind (H E x) := by
    have nn (E : Finset J) (_ : E ∈ (univ : Finset J).powerset) : 0 ≤ r E * ind (H E x) :=
      mul_nonneg (by unfold r; positivity) (ind_nonneg _)
    by_cases hx : G x
    · obtain ⟨E,he,hh⟩ := cover x hx
      apply le_trans _ (mul_le_mul_of_nonneg_left (single_le_sum nn (mem_powerset.mpr (subset_univ E))) (exp_pos _).le)
      simp only [ind,hx,hh,↓reduceIte,mul_one,r,← Real.exp_sum,sum_const,nsmul_eq_mul,← Real.exp_add]
      exact one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left he ht])
    · rw [ind,ite_eq_right hx]; exact mul_nonneg (exp_pos _).le (sum_nonneg nn)
  apply (expect_le_expect (s:=univ) fun x _ => point x).trans
  rw [← mul_expect, expect_sum_comm, add_comm 1, Real.exp_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ (mul_le_mul_of_nonneg_right bound hb)
  rw [sum_mul]; apply sum_le_sum; intro E _
  rw [← mul_expect]; exact mul_le_mul_of_nonneg_left (each E) (by unfold r; positivity)

def flip (E : Finset J) (x : Cube J) : Cube J := fun j => if j ∈ E then !(x j) else x j

def Packed (A : Finset I) (P : Cube I → Word b → Prop) (β L : ℝ) :=
  ∀ T ⊆ A, ∀ z c, (𝔼 x, ind (∃ w, P (fill T z x) w ∧ dist w c ≤ β)) ≤ L * exp (-(T.card:ℝ)/2)

lemma terminal (g : J → Gate I) (f : Cube J → Word b) (s : J → ℝ) (hs : ∀ j, 0 ≤ s j)
    (hf : Layers b W 0 J f s) (A S : Finset I) (z : Cube I) (t u : ℝ) (hu : 0 < u) :
    ∃ v : Cube J, ∀ x, (∀ i ∉ S, x i = z i) → ∃ E : Finset J,
      (E.card:ℝ) ≤ cost g t 0 (fun j => min 1 (u*s j)) S x ∧
      u * dist (f (fun j => (g j).eval x)) (f (flip E v)) ≤ cost g t 0 (fun j => min 1 (u*s j)) S x := by
  let v := fun j => sign ((g j).fixed S z)
  refine ⟨v,?_⟩; intro x hx
  let E := univ.filter fun j => (g j).eval x ≠ v j ∧ 1 ≤ u*s j
  have e (j : J) : min 1 (u*s j) * ind ((g j).eval x ≠ v j) ≤
      (g j).charge t 0 (min 1 (u*s j)) 1 S x := by
    simp only [Gate.charge, zero_mul, min_eq_right zero_le_one, zero_add,one_mul]
    have h0 := le_min zero_le_one (mul_nonneg hu.le (hs j))
    by_cases h : (g j).flex t S x
    · rw [show ind ((g j).flex t S x) = 1 by simp [ind,h]]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (ind_le_one _) h0) (ind_nonneg _)
    by_cases h' : (g j).outlier t S x
    · have a : (g j).error t S x := Or.inl h'
      simp only [ind,h,a,↓reduceIte,mul_zero,zero_add]; split <;> simp
    have a := (g j).predict t S x h h'
    rw [(g j).fixed_eq (S:=S) (x:=x) (y:=z) (fun i _ => hx i)] at a
    change (g j).eval x = v j at a
    simp only [ind,a,ne_eq,not_true_eq_false,h,↓reduceIte,mul_zero,zero_add]; split <;> norm_num
  refine ⟨E,?_,?_⟩
  · unfold E; rw [← sum_ind]; apply sum_le_sum; intro j _; apply le_trans _ (e j)
    by_cases h : (g j).eval x ≠ v j ∧ 1 ≤ u*s j
    · simp [ind,h.1,h.2,min_eq_left h.2]
    rw [ind,ite_eq_right h]; exact mul_nonneg (le_min zero_le_one (mul_nonneg hu.le (hs j))) (ind_nonneg _)
  · rw [Layers] at hf
    apply (mul_le_mul_of_nonneg_left (hf _ _) hu.le).trans
    rw [mul_sum]; apply sum_le_sum; intro j _; apply le_trans _ (e j)
    by_cases h : (g j).eval x = v j
    · simp [flip,E,h,ind]
    by_cases c : 1 ≤ u*s j
    · have a : (g j).eval x = !(v j) := by cases h1 : (g j).eval x <;> cases h2 : v j <;> grind
      simp [flip,E,h,c,ind,min_eq_left c,a]
    simp [flip,E,h,c,ind,min_eq_right (not_le.mp c).le]

def err (n t : ℝ) := (n+1) * (2 * exp (-(t^2)/2))

/-- Numerical conditions for the induction. `d` counts layers before the last two. -/
def Budget (n W t β H : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | 0, m, R, B => ∃ (L : ℕ) (T : ℝ), 0 < L ∧ 0 < T ∧ 0 < R ∧ 16 * L ≤ m ∧
      (10*T/β) * W * rate t L + W * err n t ≤ T/4 ∧
      exp (-T/R) + exp (1+t*(10*T)) * (H * exp (-(m/L/2)/2)) ≤ B
  | d+1, m, R, B => ∃ (L : ℕ) (T m' C B' : ℝ), 0 < L ∧ 0 < T ∧ 0 < R ∧ 0 < C ∧ 0 ≤ B' ∧
      16 * L ≤ m ∧ 40*T*L ≤ m ∧ 4*L*m' ≤ m ∧
      80*T*R*rate t L + (40*T*L/m/C) * W * rate t L + W * err n t ≤ T/4 ∧
      exp (-T/R) + exp (1+t*(10*T)) * B' ≤ B ∧ Budget n W t β H d m' C B'

lemma rate_nn {t : ℝ} (ht : 1 ≤ t) (L : ℕ) : 0 ≤ rate t L := by
  have h : 0 < t := by linarith
  unfold rate; positivity

lemma price_eq (p : J → Pin I) (E : Finset J) (s : J → ℝ) (A : Finset I) (R : ℝ)
    (h : active A p s R) :
    ∃ q : J → Pin I, active A q s R ∧ ∀ x, inputs q x = flip E (inputs p x) := by
  refine ⟨fun j => ⟨(p j).src, fun a => if j ∈ E then !((p j).fn a) else (p j).fn a⟩,h,fun _ => rfl⟩

lemma guess_correct (v w : Cube J) :
    ∃ E : Finset J, (E.card:ℝ) = (∑ j, ind (v j ≠ w j)) ∧ flip E w = v := by
  refine ⟨univ.filter fun j => v j ≠ w j, by rw [sum_ind], ?_⟩
  funext j; simp [flip]; cases v j <;> cases w j <;> decide

set_option maxHeartbeats 1600000 in
theorem circuit_bound {P : Cube I → Word b → Prop} {A₀ : Finset I} {W t β H : ℝ}
    (ht : 1 ≤ t) (hb : 0 < β) (hh : 0 ≤ H) (hw : W * exp (-t) ≤ 1) (hp : Packed A₀ P β H)
    (d : ℕ) {m R B : ℝ} (budget : Budget (Fintype.card I) W t β H d m R B)
    (A : Finset I) (ha : A ⊆ A₀) (hm : m ≤ A.card) (z : Cube I)
    (F : Cube J → Word b) (s : J → ℝ) (p : J → Pin I) (act : active A p s R)
    (net : Layers b W (d+1) J F s) :
    (𝔼 x, ind (P (fill A z x) (F (inputs p x)))) ≤ B := by
  focus
    induction d generalizing J m R B A z
    all_goals
      rw [Layers] at net
      obtain ⟨K, inst, g₀, f, v, hk, hv, hsum, hg, rfl, tail⟩ := net
      let g := fun k => (g₀ k).plug p
      have eq (x : Cube I) (k : K) : (g₀ k).eval (inputs p x) = (g k).eval x := ((g₀ k).plug_eval p x).symm
      simp_rw [eq]
      obtain ⟨reads,fanin⟩ := plug_reads act g₀ hg
      have hguess := (mul_le_mul_of_nonneg_right hk (exp_pos (-t)).le).trans hw
      have hw0 : 0 ≤ W := (Nat.cast_nonneg _).trans hk
      have htn : 0 ≤ t := by linarith
      have herror := mul_le_mul_of_nonneg_right hk (show 0 ≤ err (Fintype.card I) t by unfold err; positivity)
      rw [Budget] at budget
    case zero =>
      obtain ⟨L,T,hL,hT,hR,hM,he,hend⟩ := budget
      have hl : 0 < (L:ℝ) := by exact_mod_cast hL
      let u := 10*T/β
      have hu : 0 < u := by unfold u; positivity
      let w := fun k => min 1 (u*v k)
      have vw (k : K) : 0 ≤ w k ∧ w k ≤ 1 := ⟨le_min zero_le_one (mul_nonneg hu.le (hv k)),min_le_left _ _⟩
      have total : ∑ k, w k ≤ u*W := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hsum hu.le)
        rw [mul_sum]; exact sum_le_sum fun _ _ => min_le_right _ _
      obtain ⟨S,size,bad⟩ := choose g A t 0 R T w L hL ht le_rfl vw hR reads hT
        ((le_div_iff₀ hl).mpr (hM.trans hm)) (by
          rw [zero_mul,zero_mul,zero_add]
          exact (add_le_add (mul_le_mul_of_nonneg_right total (rate_nn ht L)) herror).trans he)
      apply le_trans _ hend
      apply split_bad S _ _ _ _ _ (by positivity) bad
      intro a _
      apply expose (T:=A ∩ S) inter_subset_right a
        (fun X => P (fill A z X) (f fun k => (g k).eval X) ∧ cost g t 0 w S X ≤ 10*T)
      intro y
      obtain ⟨c,hc⟩ := terminal g f v hv tail A S a t u hu
      let r := fill S a y
      let Q := fun E x => ∃ w, P (fill (A ∩ S) (fill A z r) x) w ∧ dist w (f (flip E c)) ≤ β
      apply guesses _ Q t (10*T) _ htn (by positivity) hguess
      · intro x h
        let X := fill (A ∩ S) r x
        obtain ⟨E,hE,hE'⟩ := hc X (fun i hi => by simp [X,r,fill,hi])
        refine ⟨E,hE.trans h.2,f (fun k => (g k).eval X),?_,?_⟩
        · rw [← fill_chain inter_subset_left]; exact h.1
        · apply le_of_mul_le_mul_left _ hu
          have e : u*β = 10*T := div_mul_cancel₀ _ hb.ne'
          rw [e]; exact hE'.trans h.2
      · intro E
        apply (hp _ (inter_subset_left.trans ha) _ _).trans
        apply mul_le_mul_of_nonneg_left _ hh
        exact exp_le_exp.mpr (by linarith [div_le_div_of_nonneg_right hm hl.le])
    case succ d ih instJ =>
      obtain ⟨L,T,m',C,B',hL,hT,hR,hC,hB,hM,hu',hm',he,hend,next⟩ := budget
      have hl : 0 < (L:ℝ) := by exact_mod_cast hL
      have mp : 0 < m := by linarith
      have ap := mp.trans_le hm
      let u := 40*T*L/A.card
      have hu : 0 < u := by unfold u; positivity
      have hu1 : u ≤ 1 := (div_le_one ap).mpr (hu'.trans hm)
      let w := prices v u C
      have vw (k : K) : 0 ≤ w k ∧ w k ≤ 1 := by
        refine ⟨mul_nonneg (by positivity) (le_min hC.le (hv k)),?_⟩
        exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hu.le hC.le)).trans
          ((div_mul_cancel₀ _ hC.ne').le.trans hu1)
      have total : ∑ k, w k ≤ (40*T*L/m/C)*W := by
        apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) mp hm) hC.le) hw0)
        apply le_trans _ (mul_le_mul_of_nonneg_left hsum (div_nonneg hu.le hC.le))
        rw [mul_sum]; exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have fan : u * (∑ k, ((g k).inputs.card:ℝ)) * (2 * rate t L / L) ≤ 80*T*R*rate t L := by
        apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fanin hu.le)
          (div_nonneg (mul_nonneg (by norm_num) (rate_nn ht L)) hl.le)).trans
        unfold u; field_simp; exact le_of_eq (by ring)
      obtain ⟨S,size,bad⟩ := choose g A t u R T w L hL ht hu.le vw hR reads hT
        ((le_div_iff₀ hl).mpr (hM.trans hm)) ((add_le_add (add_le_add fan
          (mul_le_mul_of_nonneg_right total (rate_nn ht L))) herror).trans he)
      apply le_trans _ hend
      apply split_bad S _ _ _ _ _ (by positivity) bad
      intro a good
      obtain ⟨Y,ys,yd,pred⟩ := simplify_layer g v hv A S a t u C hu hC
      have ym : m' ≤ Y.card := by
        have he1 := yd.trans good
        have eu : u*(A.card/L/2) = 20*T := by unfold u; field_simp; ring
        have eu' : u*m' ≤ 10*T := by
          unfold u; rw [div_mul_eq_mul_div, div_le_iff₀ ap]
          linarith only [mul_le_mul_of_nonneg_left (hm'.trans hm) hT.le]
        apply le_of_mul_le_mul_left _ hu
        linarith only [eu,eu',he1,mul_le_mul_of_nonneg_left size hu.le]
      apply expose (ys.trans inter_subset_right) a
        (fun X => P (fill A z X) (f fun k => (g k).eval X) ∧ cost g t u w S X ≤ 10*T)
      intro y
      obtain ⟨q,hq,acc⟩ := pred y
      let r := fill S a y
      let Q := fun E x => P (fill Y (fill A z r) x) (f (flip E (inputs q x)))
      apply guesses _ Q t (10*T) B' htn hB hguess
      · intro x h
        obtain ⟨E,hE,heq⟩ := guess_correct (fun j => (g j).eval (fill Y r x)) (inputs q x)
        refine ⟨E,hE.le.trans ((acc x).trans h.2),?_⟩
        unfold Q; rw [heq, ← fill_chain (ys.trans inter_subset_left)]; exact h.1
      · intro E
        obtain ⟨q',hq',eq'⟩ := price_eq q E v Y C hq
        unfold Q; simp_rw [← eq']
        exact ih next Y ((ys.trans inter_subset_left).trans ha) ym _ f v q' hq' tail

#print axioms circuit_bound
#print axioms guesses
#print axioms terminal
end Wire
