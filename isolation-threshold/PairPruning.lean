import Compiler

/-! A template is an ordinary Boolean circuit with some of its inputs treated as
    parameters. Fixing the parameter bits produces a circuit on witness bits.
    The hypothesis below refers to every such circuit, not to any tag construction. -/
namespace Half
open Filter
noncomputable section

variable {X Y : Type} {E : (X → Bool) → Prop} {D : (Y → Bool) → Prop}
  {f : X → Bool} {s : ℕ}

/-- Lift a circuit on encoded values to the full cube. On unused parameter
    encodings the resulting circuit can have any behavior. -/
theorem Net.extend (c : Net E f s) (p : X → Y)
    (w : ∀ a, E a → ∃ b, D b ∧ ∀ x, b (p x) = a x) :
    ∃ g, Net D g s ∧ ∀ x, g (p x) = f x := by
  induction c generalizing D with
  | wire h =>
    obtain ⟨b,hb,he⟩ := w _ h
    exact ⟨b,.wire hb,he⟩
  | const b => exact ⟨_,.const b,fun _ => rfl⟩
  | neg _ ih =>
    obtain ⟨b,hb,he⟩ := ih w
    exact ⟨_,.neg hb,fun x => by simp only [he]⟩
  | agree _ _ ih ig =>
    obtain ⟨b,hb,he⟩ := ih w
    obtain ⟨b',hb',he'⟩ := ig w
    exact ⟨_,.agree hb hb',fun x => by simp only [he,he']⟩
  | threshold l fs k b h _ ih =>
    classical
    have one (i) : ∃ u, i ∈ l → Net D u b ∧ ∀ x, u (p x) = fs i x := by
      by_cases hi : i ∈ l
      · obtain ⟨u,hu⟩ := ih i hi w
        exact ⟨u,fun _ => hu⟩
      · exact ⟨fun _ => false,fun h => (hi h).elim⟩
    choose u hu using one
    refine ⟨_,.threshold l u k b h (fun i hi => (hu i hi).1),fun x => ?_⟩
    have e : l.map (fun i => u i (p x)) = l.map (fun i => fs i x) :=
      List.map_congr_left fun i hi => (hu i hi).2 x
    have e' := congrArg (List.countP id) e
    simp only [List.countP_map, Function.id_comp] at e'
    rw [e']
  | share _ _ ih ig =>
    obtain ⟨b,hb,he⟩ := ih w
    have lift := ig (D := fun u => D u ∨ u = b) (by
      rintro v (hv | rfl)
      · obtain ⟨u,hu,eu⟩ := w v hv
        exact ⟨u,.inl hu,eu⟩
      · exact ⟨b,.inr rfl,he⟩)
    obtain ⟨g,hg,eg⟩ := lift
    exact ⟨g,.share hb hg,eg⟩
  | weaken _ h ih =>
    obtain ⟨b,hb,he⟩ := ih w
    exact ⟨b,hb.weaken h,he⟩

abbrev Cube (I J : Type) := (I → Bool) × (J → Bool)

def raw (I J : Type) (f : Cube I J → Bool) :=
  (∃ i, f = fun x => x.1 i) ∨ (∃ j, f = fun x => x.2 j)

/-- A shared random mask on the original witness bits. No correctness, pruning,
    or separation on any slice with a different number of solutions is used.
    Gate costs and advantage bounds are common across the entire size class. -/
def TemplatePruning := ∃ A B : ℕ → ℕ, Poly A ∧ Poly B ∧ ∀ᶠ L in atTop,
  2 ≤ A L ∧ ∃ (Ω : Type) (_ : Fintype Ω) (ρ : Law Ω),
    ∀ (I J : Type) [Fintype I] [Fintype J], Fintype.card I + Fintype.card J ≤ L →
    ∀ F, Net (raw I J) F L → ∃ mask : Ω → Cube I J → Bool,
      (∀ r, Net (raw I J) (mask r) (B L)) ∧
      ∀ p x y, x ≠ y → (∀ z, F (p,z) = true ↔ z = x ∨ z = y) →
        1/2 + 1/(A L : ℝ) ≤ ρ.av (fun r => cut (mask r (p,x)) (mask r (p,y)))

variable {n q : ℕ}

def pack (h : Hashes n q) (x : View n q) : Cube (DataPin n q) (SolPin n q) :=
  (data h x.1, assignmentBits n q x.2)

theorem pull_pin (h : Hashes n q) (pool : Pool n q) (i : Slot n) (a : Assignment n (Tag q))
    (j : Levels q) (t : Trials n) (v : Cube (DataPin n q) (SolPin n q) → Bool)
    (hv : raw (DataPin n q) (SolPin n q) v) : Net (inputs n)
      (fun x => v (pack h (Function.update pool i (x,j,t),a))) 1 := by
  rcases hv with ⟨⟨k,pin⟩,rfl⟩ | ⟨b,rfl⟩
  · by_cases e : k = i
    · subst k
      cases pin with
      | inl b =>
        simp only [pack, data, Function.update_self]
        exact .wire ⟨b,rfl⟩
      | inr p =>
        obtain ⟨r,_ | b⟩ := p <;> simp only [pack, data, Function.update_self]
        · exact .const (row h ((fun _ => false),j,t) r).2
        · exact .const ((row h ((fun _ => false),j,t) r).1 b)
    · cases pin with
      | inl b => simp only [pack, data, Function.update_of_ne e]; exact .const _
      | inr p =>
        obtain ⟨r,_ | b⟩ := p <;> simp only [pack, data, Function.update_of_ne e] <;> exact .const _
  · exact .const (assignmentBits n q a b)

def capacity (n q s : ℕ) := n + (4*n^2 * (n + (q+2)*(q+1)) + (n + 4*n^2*q)) + gadgetCost n q s

theorem cap_pins (n q s : ℕ) : Fintype.card (DataPin n q) + Fintype.card (SolPin n q) ≤
    capacity n q s := by
  have e : Fintype.card (DataPin n q) + Fintype.card (SolPin n q) =
      4*n^2 * (n + (q+2)*(q+1)) + (n + 4*n^2*q) := by
    simp only [DataPin, SolPin, Slot, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
    ring
  rw [e]
  unfold capacity
  omega

theorem Poly.pow_nat {u : ℕ → ℕ} (h : Poly u) (k : ℕ) : Poly (fun n => u n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (Poly.fixed 1 : Poly (fun _ => 1))
  | succ k ih => simp only [pow_succ]; exact ih.mul h

theorem Poly.comp_bound {u v : ℕ → ℕ} (h : Poly u) (hv : Poly v) (large : ∀ n, n ≤ v n) :
    Poly (fun n => u (v n)) := by
  obtain ⟨C,k,hc⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp hc
  obtain ⟨D,j,hd⟩ := (Poly.fixed C).mul (hv.pow_nat k)
  refine ⟨D,j,?_⟩
  filter_upwards [hd,eventually_ge_atTop a] with n hn hn'
  exact (ha _ (hn'.trans (large n))).trans hn

theorem cap_poly {q s : ℕ → ℕ} (hq : Poly q) (hs : Poly s) :
    Poly (fun n => capacity n (q n) (s n)) := by
  unfold capacity gadgetCost slotCost hashCost condCost
  repeat' first | exact hq | exact hs | exact Poly.index | apply Poly.fixed |
    apply Poly.add | apply Poly.mul

/-- The tagged pool and the varying-slot cost requirement are derived, not
    assumed. In particular the mask does not see the hybrid or the tested pair. -/
theorem compile_pruning (hyp : TemplatePruning) : PairPruning := by
  obtain ⟨A,B,ha,hb,ok⟩ := hyp
  intro q V hq he
  obtain ⟨s,hs,ev⟩ := he
  let L := fun n => capacity n (q n) (s n)
  have hl : Poly L := cap_poly hq hs
  have large : ∀ n, n ≤ L n := fun n => by dsimp [L, capacity]; omega
  obtain ⟨a,ha'⟩ := eventually_atTop.mp ok
  refine ⟨_,_,ha.comp_bound hl large,hb.comp_bound hl large,?_⟩
  filter_upwards [ev,eventually_ge_atTop a] with n hn hn'
  obtain ⟨f,hf,spec⟩ := hn
  obtain ⟨hA,Ω,inst,ρ,prune⟩ := ha' (L n) (hn'.trans (large n))
  have build (h : Hashes n (q n)) : ∃ m : Pruner n (Source n (q n)) (Tag (q n)) Ω,
      (∀ pool i r a j t, Net (inputs n) (fun x => m (Function.update pool i (x,j,t)) r a) (B (L n))) ∧
      Successful (restricted (V n) h) (fun _ => false) ρ m (1/2 + 1/(A (L n) : ℝ)) := by
    obtain ⟨g,cg,sg⟩ := compile (V n) h hf spec
    obtain ⟨F,cF,eF⟩ := cg.extend (D := raw _ _) (pack h) (by
      rintro _ (⟨i,rfl⟩ | ⟨j,rfl⟩)
      · exact ⟨_,.inl ⟨i,rfl⟩,fun _ => rfl⟩
      · exact ⟨_,.inr ⟨j,rfl⟩,fun _ => rfl⟩)
    have hc : gadgetCost n (q n) (s n) ≤ L n := by dsimp [L, capacity]; omega
    obtain ⟨mask,cm,good⟩ := prune _ _ (cap_pins n (q n) (s n)) _ (cF.weaken hc)
    refine ⟨fun p r x => mask r (pack h (p,x)), ?_, ?_⟩
    · intro pool i r b j t
      exact (cm r).restrict _ (pull_pin h pool i b j t)
    · intro pool x y hxy two
      let e := assignmentBits n (q n)
      apply good (data h pool) (e x) (e y) (e.injective.ne hxy)
      intro z
      obtain ⟨w,rfl⟩ := e.surjective z
      change F (pack h (pool,w)) = true ↔ e w = e x ∨ e w = e y
      rw [eF,sg,e.injective.eq_iff,e.injective.eq_iff]
      exact two w
  choose m hm sm using build
  exact ⟨hA,Ω,inst,ρ,m,hm,sm⟩

theorem template_collapse (hyp : TemplatePruning) (L : Language) (hL : NPpoly L) : Ppoly L :=
  collapse (compile_pruning hyp) L hL

end
end Half
