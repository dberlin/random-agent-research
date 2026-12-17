module
public import JointModel

/-! Pooling q rival transcripts into a single deviation. A private winner can
use fewer than t reads, and later patches need not be fixed in advance. -/
@[expose] public section
noncomputable section
namespace JointProbes
open Separate Finset
open scoped Classical
variable {X Y K V : Type} {R s t : ℕ} {δ : ℝ}

private theorem pack [Fintype V] (p : Law V) (D : V → Finset X) (cap : Capped p D δ)
    (pos : 0 ≤ δ) (E : V → Prop) (u q : ℕ) (size : ∀ i, (D i).card ≤ u)
    (many : (q:ℝ)*u*δ < prob p E) :
    ∃ r : Fin q → V, (∀ i, E (r i)) ∧ ∀ i j x, x ∈ D (r i) → x ∈ D (r j) → i=j := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ q ih =>
    have m : (q:ℝ)*u*δ < prob p E := by push_cast at many; nlinarith
    obtain ⟨r,e,d⟩ := ih m
    let S := univ.biUnion fun i => D (r i)
    have c : S.card ≤ q*u := (card_biUnion_le ..).trans
      ((sum_le_sum (fun i _ => size (r i))).trans_eq (by simp))
    have a := (touch_le p S D (fun x _ => cap x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) pos)
    rw [Nat.cast_mul] at a
    have some : ∃ v, E v ∧ ¬ Touch S (D v) := by
      by_contra! h
      exact (m.not_ge (le_trans (prob_mono p h) a))
    obtain ⟨v,h,n⟩ := some
    refine ⟨Fin.cons v r,?_,?_⟩
    · intro i; cases i using Fin.cases with
      | zero => exact h
      | succ j => exact e j
    intro i j x
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact fun _ _ => trivial
    · exact fun l k => False.elim (n ⟨x,mem_biUnion.mpr ⟨_,mem_univ _,k⟩,l⟩)
    · exact fun l k => False.elim (n ⟨x,mem_biUnion.mpr ⟨_,mem_univ _,l⟩,k⟩)
    · exact fun l k => congrArg Fin.succ (d _ _ x l k)

theorem rank_order {a b : ℕ} : 0 < value a b ↔ a ≤ b := by
  unfold value; split_ifs <;> norm_num <;> omega

theorem ub {a b : ℕ} : value a b ≤ 1 := by unfold value; split_ifs <;> norm_num

namespace Stage
variable [Fintype K] [Nonempty K] {P : Protocol X Y K R s t} (A : Stage P)

theorem stable_pair {i j : A.V} (ok : ¬ A.Bad i j) {F : Table X Y}
    (agree : ∀ x ∈ A.W i j, A.pairTable i j x = F x) :
    A.score i j = P.payoff F (A.key i) (A.key j) := by
  apply A.agrees
  · exact fun x h => (A.pair_left ok x h).trans (agree x (mem_union_left _ (mem_union_left _ h)))
  · exact fun x h => (A.pair_right ok x h).trans (agree x (mem_union_left _ (mem_union_right _ h)))
  · exact fun x h => agree x (mem_union_right _ h)

theorem score_le (i j : A.V) : A.score i j ≤ 1 := by linarith [A.pair i j,A.nn j i]

omit [Fintype K] [Nonempty K] in
theorem stable_order {F B : Table X Y} {i j : K} (a : P.rank F i ≤ P.rank F j)
    (e : ∀ x ∈ P.footprint F i j, F x = B x) : P.rank B i ≤ P.rank B j := by
  apply rank_order.mp
  change 0 < P.payoff B i j
  rw [← P.stable e]; exact rank_order.mpr a

def survey (F : Table X Y) (r : A.V) :=
  P.compare (P.winner F) (A.key r) ((P.tree (P.winner F)).run F) ((P.tree (A.key r)).run (A.tab r))

def actual (F : Table X Y) (r : A.V) := P.joint (A.patch r F) (P.winner F) (A.key r)

def watch (F : Table X Y) (v : A.V) :=
  P.privateRows F (P.winner F) ∪ P.joint F (P.winner F) (A.key v)

structure Later (v : A.V) (F : Table X Y) (L : Finset X) : Prop where
  ext : A.Extends F
  outside : ∀ x ∉ L, F x = A.patch v A.base x
  missed : ¬ Touch (P.privateRows F (P.winner F)) (A.D v)

structure Rival (v : A.V) (F : Table X Y) (L : Finset X) (r : A.V) : Prop where
  ok : ¬ A.Bad v r
  good : 0 < A.score v r
  clean : ¬ Touch L (A.W v r)
  safe : ¬ Touch (A.watch F v) (A.D r)

variable {v r : A.V} {F : Table X Y} {L : Finset X}

theorem versus (later : A.Later v F L) (rival : A.Rival v F L r) :
    P.rank (A.patch r F) (P.winner F) ≤ P.rank (A.patch r F) (A.key r) ∧
    ((A.survey F r).seen (A.patch r F) R) = A.actual F r ∧
    A.Respects r (A.patch r F) ∧
    (∀ x ∈ P.privateRows F (P.winner F), F x = A.patch r F x) := by
  have agree (x : X) (hx : x ∈ A.W v r) : A.pairTable v r x = A.patch r F x := by
    have h := later.outside x (fun a => rival.clean ⟨x,a,hx⟩)
    unfold pairTable patch at *; rw [h]
  have left : A.Respects v F := fun x hx => (A.own v x hx).trans
    (later.outside x fun a => rival.clean ⟨x,a,mem_union_left _ (mem_union_left _ hx)⟩).symm
  have right : A.Respects r (A.patch r F) := fun x hx => (A.pair_right rival.ok x hx).trans
    (agree x (mem_union_left _ (mem_union_right _ hx)))
  have safe (x : X) (hx : x ∈ A.watch F v) : F x = A.patch r F x :=
    (ite_eq_right (show x ∉ A.D r from fun h => rival.safe ⟨x,hx,h⟩)).symm
  have priv (x : X) (hx : x ∈ P.privateRows F (P.winner F)) := safe x (mem_union_left _ hx)
  refine ⟨le_trans (b := P.rank (A.patch r F) (A.key v)) ?_ ?_,?_,right,priv⟩
  · apply stable_order (P.wins F _)
    intro x hx
    rcases mem_union.mp hx with h|h
    · rcases mem_union.mp h with h|h
      · exact priv _ h
      · unfold Protocol.privateRows at h
        rw [← A.realizes left] at h
        have xq : x ∈ A.Q v := mem_union_left _ h
        exact (left x xq).symm.trans ((A.pair_left rival.ok x xq).trans
          (agree x (mem_union_left _ (mem_union_left _ xq))))
    · exact safe _ (mem_union_right _ h)
  · apply rank_order.mp
    change 0 < P.payoff _ _ _
    rw [← A.stable_pair rival.ok agree]; exact rival.good
  · unfold actual Protocol.joint Protocol.plan survey
    rw [P.private_replay priv,A.realizes right]

def pooled (later : A.Later v F L) (C : Finset X) (size : C.card ≤ pool s*s+1) :=
  A.basic F later.ext C size

/-- One member of the pool is still beaten after all other recorded answers
have been inserted. The same argument works after adding a fresh voter h. -/
theorem transfer (later : A.Later v F L) (rival : A.Rival v F L r)
    (miss : ¬ Touch (A.actual F r) (A.D v)) (C : Finset X) (size : C.card ≤ pool s*s+1)
    (sub : C ⊆ L) (keep : ∀ x ∈ A.actual F r, x ∈ L → x ∈ C)
    (h : A.V) (ok : ¬ A.Bad r h) (clean : ¬ Touch L (A.W r h))
    (safe : ¬ Touch (P.privateRows F (P.winner F) ∪ A.actual F r) (A.D h))
    (ignore : ¬ Touch (A.J (A.pooled later C size) h) (A.D r)) :
    A.score r h ≤ A.score (A.pooled later C size) h := by
  let e := A.pooled later C size
  let B := A.patch h (A.pairTable e r)
  have q (x : X) : x ∈ A.Q e ↔ x ∈ P.privateRows F (P.winner F) ∨ x ∈ C := mem_union
  have changes (x : X) (hx : x ∈ A.D e) : x ∈ L := by
    by_contra no
    rcases (q x).mp (A.sub e hx) with a|a
    · have out : x ∉ A.D v := fun u => later.missed ⟨x,a,u⟩
      exact (mem_filter.mp hx).2 ((later.outside x no).trans (ite_eq_right out))
    · exact no (sub a)
  have alignment (x : X) (hx : x ∈ A.W r h) : A.pairTable r h x = B x := by
    have out : x ∉ A.D e := fun a => clean ⟨x,changes x a,hx⟩
    unfold B pairTable patch; rw [ite_eq_right out]
  have rp := (A.versus later rival)
  have right : A.Respects r B := fun x hx => (A.pair_left ok x hx).trans
    (alignment x (mem_union_left _ (mem_union_left _ hx)))
  have hright : A.Respects h B := fun x hx => (A.pair_right ok x hx).trans
    (alignment x (mem_union_left _ (mem_union_right _ hx)))
  have qagree (x : X) (hx : x ∈ A.Q e) : F x = B x := by
    have a := A.own e x hx
    have eq : F x = A.patch e A.base x := a
    have outer : x ∉ A.D h := by
      rcases (q x).mp hx with b|b
      · exact fun u => safe ⟨x,mem_union_left _ b,u⟩
      · exact fun u => clean ⟨x,sub b,mem_union_left _ (mem_union_right _ (A.sub h u))⟩
    have inner : x ∉ A.D r := by
      rcases (q x).mp hx with b|b
      · exact fun u => rival.safe ⟨x,mem_union_left _ b,u⟩
      · exact fun u => clean ⟨x,sub b,mem_union_left _ (mem_union_left _ (A.sub r u))⟩
    exact eq.trans ((ite_eq_right inner).symm.trans (ite_eq_right outer).symm)
  have w : P.rank B (P.winner F) ≤ P.rank B (A.key r) := by
    apply stable_order rp.1
    intro x hx
    rcases mem_union.mp hx with a|a
    · rcases mem_union.mp a with a|a
      · unfold Protocol.privateRows at a
        rw [← P.private_replay rp.2.2.2] at a
        exact (rp.2.2.2 x a).symm.trans (qagree x ((q x).mpr (Or.inl a)))
      · unfold Protocol.privateRows at a
        rw [← A.realizes rp.2.2.1] at a
        have u : x ∈ A.Q r := mem_union_left _ a
        exact (rp.2.2.1 x u).symm.trans (right x u)
    · have no : x ∉ A.D h := fun u => safe ⟨x,mem_union_right _ a,u⟩
      have same : F x = A.patch e A.base x := by
        by_cases l : x ∈ L
        · exact A.own e x ((q x).mpr (Or.inr (keep x a l)))
        have n : x ∉ A.D v := fun u => miss ⟨x,a,u⟩
        have ne : x ∉ A.D e := fun u => l (changes x u)
        rw [later.outside x l]; unfold patch; rw [ite_eq_right n,ite_eq_right ne]
      unfold B pairTable patch at *; rw [ite_eq_right no,same]
  have he : A.Respects e B := qagree
  have agree (x : X) (hx : x ∈ A.J e h) : A.pairTable e h x = B x := by
    have ne : x ∉ A.D r := fun a => ignore ⟨x,hx,a⟩
    unfold B pairTable patch; rw [ite_eq_right ne]
  change A.score r h ≤ A.score e h
  rw [A.stable_pair ok alignment,A.agrees he hright agree]
  exact value_mono w _

variable [Fintype X] [Fintype Y] {p : Law A.V}

def noise (p : Law A.V) (L : Finset X) (r : A.V) := prob p (fun h => Touch L (A.W r h))

theorem noise_small (p : Law A.V) (δ : ℝ) (L : Finset X) (light : ¬ Touch L (A.heavy p δ)) :
    p.avg (A.noise p L) ≤ L.card*δ := by
  have a (r : A.V) : A.noise p L r ≤ ∑ x ∈ L, prob p (fun h => x ∈ A.W r h) := by
    unfold noise
    simp only [prob_mass]
    exact cover_le _ p.pos _ _ _ fun _ h => h
  apply (p.mono a).trans
  rw [avg_sum p L (fun x r => prob p fun h => x ∈ A.W r h)]
  exact (sum_le_sum (g := fun _ => δ) fun x hx => le_of_not_ge fun h =>
    light ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩).trans_eq (by simp)

def Good (p : Law A.V) (v : A.V) (F : Table X Y) (L : Finset X) (r : A.V) :=
  Strong p A.score A.Bad r ∧ A.noise p L r ≤ 0.01 ∧ A.Rival v F L r

theorem good_mass (cap : Capped p A.D δ) (pos : 0 ≤ δ)
    (tiny : (U s t:ℝ)*δ ≤ 0.000001) (cost : (L.card:ℝ)*δ ≤ 0.000001)
    (localMiss : ¬ Touch L (A.localHeavy p δ v)) (light : ¬ Touch L (A.heavy p δ))
    (elite : Elite p A.score (Strong p A.score A.Bad) v) (F : Table X Y) :
    0.008 ≤ prob p (A.Good p v F L) := by
  have clean := touch_le p L (A.W v) (δ := δ) fun x hx => le_of_not_ge fun h =>
    localMiss ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have safe := touch_le p (A.watch F v) A.D (fun x _ => cap x)
  have size : (A.watch F v).card ≤ U s t :=
    ((card_union_le ..).trans (Nat.add_le_add (P.small F) (P.joint_bound ..))).trans (by unfold U; omega)
  have ss := safe.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) pos)
  have nb := A.noise_small p δ L light
  have point (r : A.V) : probe (Strong p A.score A.Bad r)*A.score v r ≤
      probe (A.Good p v F L r) + probe (A.Bad v r) + probe (Touch L (A.W v r)) +
      100*A.noise p L r + probe (Touch (A.watch F v) (A.D r)) := by
    have a := probe_nn (A.Good p v F L r)
    have b := probe_nn (A.Bad v r)
    have c := probe_nn (Touch L (A.W v r))
    have d : 0 ≤ A.noise p L r := prob_nn _ _
    have e := probe_nn (Touch (A.watch F v) (A.D r))
    by_cases h : Strong p A.score A.Bad r
    · rw [yes h,one_mul]
      have z := A.score_le v r
      by_cases j : A.Bad v r
      · rw [yes j]; linarith
      by_cases k : Touch L (A.W v r)
      · rw [yes k]; linarith
      by_cases w : Touch (A.watch F v) (A.D r)
      · rw [yes w]; linarith
      by_cases n : A.noise p L r ≤ 0.01
      · by_cases l : 0 < A.score v r
        · rw [yes (show A.Good p v F L r from ⟨h,n,j,l,k,w⟩)]; linarith
        · linarith
      · linarith
    · rw [no h]; linarith
  have e := elite.2.trans (p.mono point)
  simp only [Law.add,Law.scale] at e
  have h := elite.1.2
  unfold prob at h ss clean ⊢
  linarith

theorem pooled_bound (cap : Capped p A.D δ) (pos : 0 ≤ δ)
    (tiny : (U s t:ℝ)*δ ≤ 0.000001) (later : A.Later v F L)
    (good : A.Good p v F L r) (miss : ¬ Touch (A.actual F r) (A.D v))
    (C : Finset X) (size : C.card ≤ pool s*s+1)
    (sub : C ⊆ L) (keep : ∀ x ∈ A.actual F r, x ∈ L → x ∈ C) :
    let e := A.pooled later C size
    0.56 ≤ p.avg (A.score e) + prob p (fun h => Touch (A.J e h) (A.D r)) := by
  intro e
  let Z := P.privateRows F (P.winner F) ∪ A.actual F r
  have zc : Z.card ≤ U s t :=
    ((card_union_le ..).trans (Nat.add_le_add (P.small F) (P.joint_bound ..))).trans (by unfold U; omega)
  have a := (touch_le p Z A.D (fun x _ => cap x)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr zc) pos)
  have b := good.1.2
  have c := good.2.1
  have point (h : A.V) : A.score r h ≤ A.score e h + probe (A.Bad r h) +
      probe (Touch L (A.W r h)) + probe (Touch Z (A.D h)) + probe (Touch (A.J e h) (A.D r)) := by
    have le := A.score_le r h
    have nn := A.nn e h
    have q := probe_nn (A.Bad r h)
    have u := probe_nn (Touch L (A.W r h))
    have w := probe_nn (Touch Z (A.D h))
    have y := probe_nn (Touch (A.J e h) (A.D r))
    by_cases h₁ : A.Bad r h
    · rw [yes h₁]; linarith
    by_cases h₂ : Touch L (A.W r h)
    · rw [yes h₂]; linarith
    by_cases h₃ : Touch Z (A.D h)
    · rw [yes h₃]; linarith
    by_cases h₄ : Touch (A.J e h) (A.D r)
    · rw [yes h₄]; linarith
    have tr : A.score r h ≤ A.score e h :=
      A.transfer later good.2.2 miss C size sub keep h h₁ h₂ h₃ h₄
    linarith
  have d := good.1.1.trans_le (p.mono point)
  simp only [Law.add] at d
  unfold noise at c
  unfold prob at a b c ⊢
  linarith

/-- Lemma 3. Patches made after the current restriction may depend on it.
The survey uses the two prescribed transcripts even if a voter is incompatible. -/
theorem pooling_with (cap : Capped p A.D δ) (pos : 0 ≤ δ)
    (limit : ∀ e, A.D e ⊆ L → p.avg (A.score e) ≤ 1/2)
    (tiny : (U s t:ℝ)*δ ≤ 0.000001) (many : (pool s:ℝ)*U s t*δ ≤ 0.000001)
    (cost : (L.card:ℝ)*δ ≤ 0.000001) (localMiss : ¬ Touch L (A.localHeavy p δ v))
    (light : ¬ Touch L (A.heavy p δ)) (elite : Elite p A.score (Strong p A.score A.Bad) v)
    (later : A.Later v F L) :
    0.004 ≤ prob p (fun r => Touch ((A.survey F r).seen (A.patch r F) R) (A.D v) ∧
      A.Respects r (A.patch r F) ∧
      (∀ x ∈ P.privateRows F (P.winner F), F x = A.patch r F x)) := by
  by_contra! small
  let E := fun r => A.Good p v F L r ∧ ¬ Touch (A.actual F r) (A.D v)
  have g := A.good_mass cap pos tiny cost localMiss light elite F
  have high : (pool s:ℝ)*U s t*δ < prob p E := by
    have diff (r : A.V) : probe (A.Good p v F L r) ≤ probe (E r) +
        probe (Touch ((A.survey F r).seen (A.patch r F) R) (A.D v) ∧
        A.Respects r (A.patch r F) ∧
        (∀ x ∈ P.privateRows F (P.winner F), F x = A.patch r F x)) := by
      by_cases a : A.Good p v F L r
      · rw [yes a]
        by_cases b : Touch (A.actual F r) (A.D v)
        · have u := (A.versus later a.2.2).2
          rw [u.1,yes (And.intro b u.2)]; exact le_add_of_nonneg_left (probe_nn _)
        · rw [yes (show E r from ⟨a,b⟩)]; exact le_add_of_nonneg_right (probe_nn _)
      · rw [no a]; exact add_nonneg (probe_nn _) (probe_nn _)
    have z := p.mono diff
    rw [Law.add] at z
    unfold prob at g small ⊢
    linarith
  obtain ⟨r,all,disj⟩ := pack p A.D cap pos E (U s t) (pool s) A.D_size high
  let C := univ.biUnion fun i => A.actual F (r i) ∩ L
  have size : C.card ≤ pool s*s+1 := by
    apply (card_biUnion_le ..).trans
    apply (sum_le_sum (g := fun _ => s) fun i _ =>
      (card_le_card inter_subset_left).trans (P.joint_bound ..)).trans
    simp
  have sub : C ⊆ L := by
    intro x hx
    obtain ⟨i,_,a⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp a).2
  let e := A.pooled later C size
  have slack : A.D e ⊆ L := by
    intro x h
    by_contra out
    have q : x ∈ P.privateRows F (P.winner F) ∪ C := A.sub e h
    have priv := (mem_union.mp q).resolve_right (fun a => out (sub a))
    have ne : x ∉ A.D v := fun a => later.missed ⟨x,priv,a⟩
    exact (mem_filter.mp h).2 ((later.outside x out).trans (ite_eq_right ne))
  have upper := limit e slack
  have hit (i : Fin (pool s)) :
      0.06 ≤ mass p.wt (fun h => Touch (A.J e h) (A.D (r i))) := by
    have keep : ∀ x ∈ A.actual F (r i), x ∈ L → x ∈ C :=
      fun x a b => mem_biUnion.mpr ⟨i,mem_univ _,mem_inter.mpr ⟨a,b⟩⟩
    have low := A.pooled_bound cap pos tiny later (all i).1 (all i).2 C size sub keep
    rw [← prob_mass]
    dsimp only at low
    change p.avg (A.score (A.pooled later C size)) ≤ _ at upper
    unfold e; linarith
  have h := (sum_le_sum (s := univ) fun i _ => hit i).trans
    (pooled_hits p.wt p.pos p.total (fun i => A.D (r i)) disj (A.J e) s (fun _ => P.joint_bound ..))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pool] at h
  push_cast at h
  linarith

theorem pooling (opt : Equilibrium p A.D δ A.score) (pos : 0 ≤ δ)
    (tiny : (U s t:ℝ)*δ ≤ 0.000001) (many : (pool s:ℝ)*U s t*δ ≤ 0.000001)
    (cost : (L.card:ℝ)*δ ≤ 0.000001) (localMiss : ¬ Touch L (A.localHeavy p δ v))
    (light : ¬ Touch L (A.heavy p δ)) (elite : Elite p A.score (Strong p A.score A.Bad) v)
    (later : A.Later v F L) :
    0.004 ≤ prob p (fun r => Touch ((A.survey F r).seen (A.patch r F) R) (A.D v) ∧
      A.Respects r (A.patch r F) ∧
      (∀ x ∈ P.privateRows F (P.winner F), F x = A.patch r F x)) :=
  A.pooling_with opt.1 pos (fun e sub => A.limit opt e (by
    rintro ⟨x,h,k⟩; exact light ⟨x,sub h,k⟩)) tiny many cost localMiss light elite later

#print axioms pooling_with
#print axioms pooling
#print axioms transfer
#print axioms good_mass
end Stage
end JointProbes
