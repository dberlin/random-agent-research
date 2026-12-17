module
public import DepthProofRestriction

@[expose] public section
noncomputable section
namespace Oracle.PH.Depth
open Function Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The local condition measures the total mass sent to any one completed block.
It is needed only for blocks appearing in a certificate of the approximator. -/
def Switchable (p : ι → Cell κ → ℝ) (r : ℕ) (a : ℝ) :=
  ∀ C : Term ι κ, C.sites.card ≤ r → ∀ i t,
    mass (p i) (fun s => C.ready i s ∧ C.settle i s = t) ≤ a * p i t

def Advance (p : ι → Cell κ → ℝ) (r : ℕ) (U : Finset ι) :=
  ∀ (D : Rest ι κ → Prop), Closed D → Within D U →
  ∀ (f : TestFn (ι × κ)) (b : Bool), Cert r b f → ∀ (s : ℕ) (C : Term ι κ), C.sites.card ≤ r →
    mass (wt p) (fun x => D x ∧ C.may x ∧ Bad b f s x) ≤
      2*δ s * mass (wt p) (fun x => D x ∧ C.must x)

variable {p : ι → Cell κ → ℝ} {r : ℕ} {a : ℝ} {U : Finset ι}
    {D : Rest ι κ → Prop} {f : TestFn (ι × κ)} {b : Bool}

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem Cert.frozen (hf : Cert r b f) (i : ι) (v : κ → Bool) :
    Cert r b (fun y => f (freeze i v y)) :=
  Thin.project (w := 1) (k := 0) (freeze_project i v) hf

theorem unresolved (hp : ∀ i t, 0 ≤ p i t) (hsw : Switchable p r a) (ha : 0 ≤ a)
    (har : r*a ≤ 1/8) (ih : ∀ V, V ⊂ U → Advance p r V) (hd : Closed D) (hu : Within D U)
    (hf : Cert r b f) (s : ℕ) (C : Term ι κ) (hc : C.sites.card ≤ r) :
    mass (wt p) (fun x => D x ∧ C.may x ∧ Bad b f s x ∧ ¬ C.must x) ≤
      δ s * mass (wt p) (fun x => D x ∧ C.must x) := by
  let E (x : Rest ι κ) := D x ∧ C.must x
  let B (x : Rest ι κ) := D x ∧ C.may x ∧ Bad b f s x
  have hwt := pos p hp
  have hn := mass_nonneg hwt E
  let P (u : ι × κ) (x : Rest ι κ) := C.ready u.1 (x u.1) ∧ B x
  have hmem (x) (h : D x ∧ C.may x ∧ Bad b f s x ∧ ¬ C.must x) : ∃ u ∈ C.sites, P u x := by
    obtain ⟨u,hc',hv⟩ := Term.unsettled h.2.1 h.2.2.2
    exact ⟨u,hc',hv,h.1,h.2.1,h.2.2.1⟩
  have hb : 0 ≤ 8*δ s := by have := δpos s; positivity
  refine (mass_union hwt C.sites P hmem (b := a*(8*δ s)*mass (wt p) E) ?_).trans ?_
  swap
  · change C.sites.card * (a*(8*δ s)*mass (wt p) E) ≤ δ s * mass (wt p) E
    have hca := (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (C.sites.card:ℝ) ≤ r) ha).trans har
    linarith only [mul_le_mul_of_nonneg_right hca (mul_nonneg hb hn)]
  intro u _
  let i := u.1
  by_cases hi : i ∈ U
  · apply mass_charge hp i (C.settle i) (C.ready i) B E a (8*δ s) hb (hsw C hc i)
    intro c hr
    let t := C.settle i c
    let G (v : Bool) := fun y => f (freeze i (value c v) y)
    let A (x : Rest ι κ) := D x ∧ C.may x ∧ ∃ v, Bad b (G v) (s-1) x
    refine (mass_exchange hp i c t B A ?_).trans (mul_le_mul_of_nonneg_left ?_ (hp i c))
    · rintro x hx ⟨hdx,hcx,hbx⟩
      subst c
      exact ⟨hd x hdx i _ (Term.settled_refines hcx hr),Term.settled_may i hcx,hbx.branch i t⟩
    let F (x : Rest ι κ) := x i = t ∧ D x
    have hF : Closed F := (Closed.fix i t rfl).and hd
    have hU : Within F (U.erase i) := by
      rintro x ⟨hx,h⟩ j hj
      exact mem_erase.mpr ⟨by rintro rfl; rw [hx] at hj; contradiction,hu x h j hj⟩
    have hI := ih _ (erase_ssubset hi) F hF hU
    let Q (v : Bool) (x : Rest ι κ) := F x ∧ C.may x ∧ Bad b (G v) (s-1) x
    have hm (x) (h : x i = t ∧ A x) : ∃ v ∈ univ, Q v x := by
      obtain ⟨hx,hdx,hmx,v,hv⟩ := h
      exact ⟨v,mem_univ _,⟨hx,hdx⟩,hmx,hv⟩
    refine (mass_union hwt univ Q hm (fun v _ => hI (G v) b (hf.frozen i _) (s-1) C hc)).trans ?_
    have hδ : δ (s-1) ≤ 2*δ s := by
      cases s with
      | zero => norm_num [δ]
      | succ s => rw [Nat.add_sub_cancel,δ,δ,pow_succ]; exact le_of_eq (by ring)
    simp only [card_univ,Fintype.card_bool,Nat.cast_ofNat,← mul_assoc]
    exact mul_le_mul (by linarith) (mass_mono hwt (fun x h => ⟨h.1.1,h.1.2,h.2⟩))
      (mass_nonneg hwt _) hb
  · have he : mass (wt p) (P u) = 0 := by
      unfold mass; apply sum_eq_zero; intro x _
      rw [ind_no (show ¬P u x from fun h => hi (hu x h.2.1 i h.1.1)),mul_zero]
    rw [he]; exact mul_nonneg (mul_nonneg ha hb) hn

/-- Partition by the first compatible certificate. Earlier certificates stay
impossible under additional fixings, even when only some of the live
positions in a block are replaced by ones. -/
theorem primary (hp : ∀ i t, 0 ≤ p i t) (hsw : Switchable p r a) (ha : 0 ≤ a)
    (har : r*a ≤ 1/8) (ih : ∀ V, V ⊂ U → Advance p r V) (hd : Closed D) (hu : Within D U)
    (hf : Cert r b f) (s : ℕ) :
    mass (wt p) (fun x => D x ∧ Bad b f s x) ≤ δ s * mass (wt p) D := by
  have hwt := pos p hp
  cases s with
  | zero => simp only [Bad,and_true,δ,pow_zero,one_mul,le_refl]
  | succ s =>
    let S := univ.filter (fun z => f z = b)
    have cover : ∀ x, D x → Bad b f (s+1) x → ∃ z ∈ S, ∃ y, expose x y = z := by
      intro x _ h
      by_contra hn
      apply h
      intro _ _
      refine ⟨∅,by simp,fun y _ => ?_⟩
      have hne : f (expose x y) ≠ b := fun he => hn ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,y,rfl⟩
      cases b <;> simpa using hne
    have good : ∀ z ∈ S, f z = b := fun _ h => (mem_filter.mp h).2
    clear_value S
    induction S using Finset.induction_on generalizing D with
    | empty =>
      have he : mass (wt p) (fun x => D x ∧ Bad b f (s+1) x) = 0 := by
        unfold mass; apply sum_eq_zero; intro x _
        have hh : ¬ (D x ∧ Bad b f (s+1) x) := by
          intro h; obtain ⟨_,h',_⟩ := cover x h.1 h.2; simp at h'
        rw [ind_no hh,mul_zero]
      rw [he]; exact mul_nonneg (δpos _).le (mass_nonneg hwt _)
    | @insert z S _ rec =>
      obtain ⟨t,ht,he⟩ := hf z (good z (mem_insert_self ..))
      let C : Term ι κ := ⟨t,z⟩
      let D' := fun x => D x ∧ ¬ C.may x
      have hcov : ∀ x, D' x → Bad b f (s+1) x → ∃ w ∈ S, ∃ y, expose x y = w := by
        intro x hx hb
        obtain ⟨w,hw,y,hy⟩ := cover x hx.1 hb
        rcases mem_insert.mp hw with e|h
        · exact False.elim (hx.2 (Term.may_of_match (z := y) (fun u _ => congrFun (hy.trans e) u)))
        · exact ⟨w,h,y,hy⟩
      have h' := rec (hd.and C.closed_nomay) (fun x h => hu x h.1) hcov
        (fun w hw => good w (mem_insert_of_mem hw))
      rw [mass_split _ _ C.may,mass_split (wt p) D C.may,mul_add]
      apply add_le_add
      · refine (mass_mono hwt ?_).trans ((unresolved hp hsw ha har ih hd hu hf (s+1) C ht).trans
          (mul_le_mul_of_nonneg_left (mass_mono hwt (fun _ h => ⟨h.1,Term.may_of_must h.2⟩)) (δpos _).le))
        rintro x ⟨⟨hx,hb⟩,hm⟩
        refine ⟨hx,hm,hb,fun hh => ?_⟩
        apply hb
        intro y hy
        have hv := he _ (Term.match_of_must hh y)
        have := hv.symm.trans hy; simp at this
      · exact (mass_mono hwt (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)).trans h'

theorem advance (hp : ∀ i t, 0 ≤ p i t) (hsw : Switchable p r a) (ha : 0 ≤ a)
    (har : r*a ≤ 1/8) (U : Finset ι) : Advance p r U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro D hd hu f b hf s C hc
    rw [mass_split _ _ C.must,two_mul,add_mul]
    apply add_le_add
    · exact (mass_mono (pos p hp) (fun _ h => ⟨⟨h.1.1,h.2⟩,h.1.2.2⟩)).trans
        (primary hp hsw ha har ih (hd.and C.closed_must) (fun _ h => hu _ h.1) hf s)
    · exact (mass_mono (pos p hp) (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩)).trans
        (unresolved hp hsw ha har ih hd hu hf s C hc)

theorem switching (hp : ∀ i t, 0 ≤ p i t) (hn : ∀ i, ∑ t, p i t = 1)
    (hsw : Switchable p r a) (ha : 0 ≤ a) (har : r*a ≤ 1/8) (hf : Cert r b f) (s : ℕ) :
    mass (wt p) (fun x => ¬Cert s (!b) (fun z => f (expose x z))) ≤ δ (s+1) := by
  have h := primary hp hsw ha har (U := univ) (fun V _ => advance hp hsw ha har V)
    (D := fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => mem_univ _) hf (s+1)
  simpa [Bad,mass,norm p hn] using h

#print axioms switching
end Oracle.PH.Depth
end
