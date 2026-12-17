module
public import JointProbes

/-! Minimax on the polytope of record mixtures subject to marginal caps.
The pure deviation lemma perturbs the equilibrium only on slack rows. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset
open scoped Classical
variable {V X I : Type} [Fintype V] [Fintype I]

def probe (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem yes {P : Prop} (h : P) : probe P = 1 := ite_eq_left h
@[simp] theorem no {P : Prop} (h : ¬ P) : probe P = 0 := ite_eq_right h

theorem probe_mono {P Q : Prop} (h : P → Q) : probe P ≤ probe Q := by
  unfold probe; split <;> split <;> norm_num
  all_goals tauto

theorem probe_nn (P : Prop) : 0 ≤ probe P := by unfold probe; split <;> norm_num
theorem probe_le (P : Prop) : probe P ≤ 1 := by unfold probe; split <;> norm_num

def prob (p : Law V) (P : V → Prop) := p.avg fun v => probe (P v)

theorem prob_mass (p : Law V) (P : V → Prop) : prob p P = mass p.wt P := by
  simp [prob,mass,Law.avg,probe,sum_filter]

theorem prob_mono (p : Law V) {P Q : V → Prop} (h : ∀ v, P v → Q v) : prob p P ≤ prob p Q :=
  p.mono fun v => probe_mono (h v)

theorem avg_sum (p : Law V) (s : Finset X) (f : X → V → ℝ) :
    p.avg (fun v => ∑ x ∈ s, f x v) = ∑ x ∈ s, p.avg (f x) := by
  simp only [Law.avg,mul_sum]; rw [sum_comm]

theorem avg_sub (p : Law V) (f g : V → ℝ) :
    p.avg (fun v => f v - g v) = p.avg f - p.avg g := by
  simp only [Law.avg,mul_sub,sum_sub_distrib]

def Touch (a b : Finset X) := ∃ x ∈ a, x ∈ b

theorem touch_comm {a b : Finset X} : Touch a b ↔ Touch b a := by
  simp only [Touch,and_comm]

theorem touch_le (p : Law V) (s : Finset X) (D : V → Finset X) {δ : ℝ}
    (cap : ∀ x ∈ s, prob p (fun v => x ∈ D v) ≤ δ) :
    prob p (fun v => Touch s (D v)) ≤ s.card*δ := by
  rw [prob_mass]
  refine (cover_le _ p.pos s _ (fun x v => x ∈ D v) (fun _ h => h)).trans ?_
  simp only [← prob_mass]
  exact (sum_le_sum cap).trans_eq (by simp)

theorem paired (p : Law V) (score : V → V → ℝ) (pair : ∀ i j, score i j + score j i = 1) :
    p.avg (fun i => p.avg (score i)) = 1/2 := by
  have e (i : V) : p.avg (score i) + p.avg (fun j => score j i) = 1 := by
    rw [← Law.add]; simp only [pair,Law.const]
  have a := p.add (fun i => p.avg (score i)) (fun i => p.avg (fun j => score j i))
  simp only [e,Law.const] at a
  rw [← p.swap p score] at a
  linarith

def Capped (p : Law V) (D : V → Finset X) (δ : ℝ) := ∀ x, prob p (fun v => x ∈ D v) ≤ δ

def Equilibrium (p : Law V) (D : V → Finset X) (δ : ℝ) (score : V → V → ℝ) :=
  Capped p D δ ∧ ∀ q : Law V, Capped q D δ → q.avg (fun v => p.avg (score v)) ≤ 1/2

def Limits (p : Law V) (D : V → Finset X) (rate : X → ℝ) :=
  ∀ x, prob p (fun v => x ∈ D v) ≤ rate x

def Saddle (p : Law V) (D : V → Finset X) (rate : X → ℝ) (score : V → V → ℝ) :=
  Limits p D rate ∧ ∀ q : Law V, Limits q D rate → q.avg (fun v => p.avg (score v)) ≤ 1/2

private def feasible (D : V → Finset X) (δ : X → ℝ) : Set (V → ℝ) :=
  {a | (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ ∀ x, mass a (fun v => x ∈ D v) ≤ δ x}

private theorem feasible_compact (D : V → Finset X) (δ : X → ℝ) : IsCompact (feasible D δ) := by
  have cl : IsClosed (feasible D δ) := by
    have e : feasible D δ = (⋂ i : V, {a : V → ℝ | 0 ≤ a i}) ∩
        ({a | ∑ i, a i = 1} ∩ (⋂ x, {a | mass a (fun v => x ∈ D v) ≤ δ x})) := by
      ext; simp [feasible]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i)
          continuous_const))
  apply isCompact_Icc.of_isClosed_subset cl (s := Set.Icc (0 : V → ℝ) 1)
  intro a ha
  refine ⟨ha.1, fun i => ?_⟩
  exact (single_le_sum (f := a) (fun j _ => ha.1 j) (mem_univ i)).trans_eq ha.2.1

private theorem feasible_convex (D : V → Finset X) (δ : X → ℝ) : Convex ℝ (feasible D δ) := by
  intro a ha b hb x y hx hy h
  refine ⟨fun i => add_nonneg (mul_nonneg hx (ha.1 i)) (mul_nonneg hy (hb.1 i)), ?_,fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      ha.2.1, hb.2.1, mul_one, h]
  · simp only [mass,Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ha.2.2 i) hx)
      (mul_le_mul_of_nonneg_left (hb.2.2 i) hy)).trans
    rw [← add_mul,h,one_mul]

def point (i : V) : Law V where
  wt v := probe (v=i)
  pos _ := probe_nn _
  total := by simp [probe]

@[simp] theorem point_avg (i : V) (f : V → ℝ) : (point i).avg f = f i := by
  simp [Law.avg,point,probe,ite_mul]

theorem constrained (D : V → Finset X) (δ : X → ℝ) (nonneg : ∀ x, 0 ≤ δ x) (v : V) (empty : D v = ∅)
    (score : V → V → ℝ) (pair : ∀ i j, score i j + score j i = 1) :
    ∃ p, Saddle p D δ score := by
  let F (a b : V → ℝ) := ∑ i, a i * ∑ j, b j * score j i
  have ne : (feasible D δ).Nonempty := by
    refine ⟨(point v).wt,(point v).pos,(point v).total,fun x => ?_⟩
    rw [← prob_mass,prob,point_avg,empty,no (notMem_empty x)]; exact nonneg x
  have cv := feasible_convex D δ
  have cp := feasible_compact D δ
  have left (b : V → ℝ) : QuasiconvexOn ℝ (feasible D δ) (fun a => F a b) := by
    intro r a ha c hc x y hx hy h
    refine ⟨cv ha.1 hc.1 hx hy h, ?_⟩
    have e : F (x • a + y • c) b = x * F a b + y * F c b := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, ← mul_sum]
    change F _ _ ≤ r
    rw [e]
    apply (add_le_add (mul_le_mul_of_nonneg_left ha.2 hx) (mul_le_mul_of_nonneg_left hc.2 hy)).trans
    rw [← add_mul,h,one_mul]
  have right (a : V → ℝ) : QuasiconcaveOn ℝ (feasible D δ) (F a) := by
    intro r b hb c hc x y hx hy h
    refine ⟨cv hb.1 hc.1 hx hy h, ?_⟩
    have e : F a (x • b + y • c) = x * F a b + y * F a c := by
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        sum_add_distrib, ← mul_sum, mul_add]
      rw [mul_sum, mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
        (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    rw [e]
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hb.2 hx) (mul_le_mul_of_nonneg_left hc.2 hy))
    rw [← add_mul,h,one_mul]
  obtain ⟨a,ha,b,hb,saddle⟩ := Sion.exists_isSaddlePointOn (f := F) ne cv cp
    (fun b _ => (show Continuous (fun a => F a b) by unfold F; fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun b _ => left b) cv ne cp
    (fun a _ => (show Continuous (F a) by unfold F; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun a _ => right a)
  let q : Law V := ⟨b,hb.1,hb.2.1⟩
  let p : Law V := ⟨a,ha.1,ha.2.1⟩
  have self : F b b = 1/2 := (q.swap q score).symm.trans (paired q score pair)
  refine ⟨p,fun x => ?_,fun r hr => ?_⟩
  · rw [prob_mass]; exact ha.2.2 x
  · rw [r.swap p score]
    exact (saddle b hb r.wt ⟨r.pos,r.total,fun x => (prob_mass r _).symm.le.trans (hr x)⟩).trans_eq self

def dilute (p : Law V) (v : V) (ε : ℝ) (pos : 0 ≤ ε) (small : ε ≤ 1) : Law V where
  wt i := (1-ε)*p.wt i + ε*(point v).wt i
  pos i := add_nonneg (mul_nonneg (by linarith) (p.pos i)) (mul_nonneg pos ((point v).pos i))
  total := by rw [sum_add_distrib,← mul_sum,← mul_sum,p.total,Law.total]; ring

theorem dilute_avg (p : Law V) (v : V) (ε : ℝ) (pos : 0 ≤ ε) (small : ε ≤ 1) (f : V → ℝ) :
    (dilute p v ε pos small).avg f = (1-ε)*p.avg f + ε*f v := by
  nth_rw 1 [← point_avg v f]
  simp only [Law.avg,dilute,add_mul,sum_add_distrib,mul_assoc,← mul_sum]

theorem deviation {D : V → Finset X} {δ : X → ℝ} {score : V → V → ℝ} {p : Law V}
    (opt : Saddle p D δ score) (pair : ∀ i j, score i j + score j i = 1)
    (v : V) (slack : ∀ x ∈ D v, prob p (fun i => x ∈ D i) < δ x) : p.avg (score v) ≤ 1/2 := by
  let gap (x : X) := δ x - prob p (fun i => x ∈ D i)
  let s := insert (1:ℝ) ((D v).image gap)
  have ne : s.Nonempty := ⟨1,mem_insert_self ..⟩
  let ε := s.min' ne
  have pos : 0 < ε := by
    have mem : ε ∈ s := min'_mem _ _
    rcases mem_insert.mp mem with e|e
    · rw [e]; norm_num
    · obtain ⟨x,hx,e⟩ := mem_image.mp e
      rw [← e]; exact sub_pos.mpr (slack x hx)
  have le : ε ≤ 1 := min'_le _ _ (mem_insert_self ..)
  have cap : Limits (dilute p v ε pos.le le) D δ := by
    intro x
    unfold prob; rw [dilute_avg]
    have a := opt.1 x
    have b : 0 ≤ prob p (fun i => x ∈ D i) := by
      rw [prob_mass]; exact sum_nonneg fun _ _ => p.pos _
    change (1-ε)*prob p (fun i => x ∈ D i) + ε*probe (x ∈ D v) ≤ δ x
    by_cases h : x ∈ D v
    · have c : ε ≤ gap x := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem gap h))
      unfold gap at c; rw [yes h]; nlinarith
    · rw [no h]; nlinarith
  have a := opt.2 _ cap
  rw [dilute_avg,paired p score pair] at a
  nlinarith

theorem optimal (D : V → Finset X) (δ : ℝ) (nonneg : 0 ≤ δ) (v : V) (empty : D v = ∅)
    (score : V → V → ℝ) (pair : ∀ i j, score i j + score j i = 1) :
    ∃ p, Equilibrium p D δ score :=
  constrained D (fun _ => δ) (fun _ => nonneg) v empty score pair

theorem pure {D : V → Finset X} {δ : ℝ} {score : V → V → ℝ} {p : Law V}
    (opt : Equilibrium p D δ score) (pair : ∀ i j, score i j + score j i = 1)
    (v : V) (slack : ∀ x ∈ D v, prob p (fun i => x ∈ D i) < δ) : p.avg (score v) ≤ 1/2 :=
  deviation (δ := fun _ => δ) opt pair v slack

#print axioms constrained
#print axioms deviation
#print axioms optimal
#print axioms pure
end JointProbes
