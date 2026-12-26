module

public import GrowingErosion
public import PrintedIntervals

@[expose] public section
noncomputable section
namespace LeakyCovers.IteratedIntervals
open Finset Filter FacetErosion PrintedIntervals IteratedErosion
open scoped Classical Topology

/-! Printed lists are fixed before the first cut. Scan every ordered
history and choose the first minimum of the actual integer flag counts.
The soundness statement covers all completions of the winning table. -/

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

private theorem constant [Nonempty X] (v : ℝ) : avg (fun _ : X => v) = v := by
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

private theorem scale (v : ℝ) (f : X → ℝ) : avg (fun x => v*f x) = v*avg f := by
  simp only [avg,← mul_sum,mul_div_assoc]

private theorem sumAvg (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg,div_eq_mul_inv,sum_mul]; rw [sum_comm]

private theorem exchange (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg,div_eq_mul_inv,← sum_mul]; rw [sum_comm,mul_right_comm]

private theorem transport (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg,Equiv.sum_comp,Fintype.card_congr e]; rfl

variable {I J Z G Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Z] [Fintype Ω] [Nonempty Ω] {D : Ω → Finset J} {q H h K L : ℕ} {δ : ℝ}

/-- Each non-skipped sheet is charged according to its own pre-cut votes.
The event charged here is an actual printed flag, not semantic instability. -/
theorem sheet_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I)) (L : ℕ)
    {f : (I → Bool) → G} {A : Option (Sheet I G)} (valid : Valid K f A) :
    avg (fun w : History Ω L => columnWidth A (cut D policy w)) ≤
      price (L*menuPrice (Fintype.card J) K q H h δ) A := by
  cases A with
  | none => simp only [price,columnWidth,printCell,flag,Nat.cast_one,constant,le_refl]
  | some A =>
    apply le_min
    · apply (mono fun w => ?_).trans_eq (constant 1)
      apply (mono fun y => ?_).trans_eq (constant 1)
      cases printCell (cut D policy w) y (some A) <;> simp [flag]
    apply (mono fun w => fixed_bound valid.2 (cut D policy w)).trans
    rw [scale,sumAvg,sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sum_le_sum; intro t _
    rw [scale]
    exact mul_le_mul_of_nonneg_left (iterated_erosion menu hd hp hm hk (A.test t)
      (A.support t) (valid.1 t) policy L) (valid.2.nonneg t)

/-- Enumerate histories in any specified order, without deduplication. -/
abbrev Order (Ω : Type*) [Fintype Ω] (L : ℕ) :=
  Fin (Fintype.card (History Ω L)) ≃ History Ω L

def listed (D : Ω → Finset J) (policy : List Ω → Finset I → (J ↪ I)) (ix : Order Ω L)
    (i : Fin (Fintype.card (History Ω L))) := cut D policy (ix i)

theorem selected_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I))
    (fresh : Fresh policy) (space : q*L + Fintype.card J ≤ Fintype.card I)
    (ix : Order Ω L) (f : Z → (I → Bool) → G) (A : Z → Option (Sheet I G))
    (valid : ∀ z, Valid K (f z) (A z)) :
    let E := listed D policy ix
    meanWidth A (E (chosen A E)) ≤ avg (fun z => price (L*menuPrice (Fintype.card J) K q H h δ) (A z)) := by
  intro E
  have sz (i) : (E i).card = q*L := cut_size menu fresh space _
  have win (i) : meanWidth A (E (chosen A E)) ≤ meanWidth A (E i) := by
    rw [normalized A _ (sz _),normalized A _ (sz _)]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((optimal A E).1 i)) (by positivity)
  apply ((constant _).symm.trans_le (mono win)).trans
  have eq : avg (fun i => meanWidth A (E i)) = avg (fun w => meanWidth A (cut D policy w)) :=
    transport ix (fun w => meanWidth A (cut D policy w))
  rw [eq]; unfold meanWidth; rw [exchange]
  exact mono fun z => sheet_bound menu hd hp hm hk policy L (valid z)

def weight (A : Sheet I G) := ∑ t, A.weight t

theorem complete_bound (menu : Menu D q H h δ) (hd : 0 ≤ δ) (hp : 0 < H)
    (hm : H ≤ Fintype.card J) (hk : 1 ≤ K) (policy : List Ω → Finset I → (J ↪ I))
    (fresh : Fresh policy) (space : q*L + Fintype.card J ≤ Fintype.card I)
    (ix : Order Ω L) (f : Z → (I → Bool) → G) (A : Z → Sheet I G)
    (valid : ∀ z, Valid K (f z) (some (A z))) :
    let E := listed D policy ix
    let P := fun z => some (A z)
    meanWidth P (E (chosen P E)) ≤ 2*(L*menuPrice (Fintype.card J) K q H h δ)*avg (fun z => weight (A z)) := by
  intro E P
  apply (selected_bound menu hd hp hm hk policy fresh space ix f P valid).trans
  rw [← scale]
  apply mono; intro z
  unfold P price weight
  rw [mul_assoc 2, mul_comm (L * menuPrice _ _ _ _ _ _)]
  exact min_le_right ..

/-- The actual cell table has a common label/ambiguity value for every
query label. Its interval covers every completion, even at a tie. -/
def Certified (f : Z → (I → Bool) → G) (P : Z → Option (Sheet I G)) (E : Finset I) : Prop :=
  (∀ z x g, let pair := interval g (printCell E (project E x) (P z))
            pair.1 ≤ ind (f z x = g) ∧ ind (f z x = g) ≤ pair.2) ∧
  ∀ g, let pair := aggregate P E g
       let truth := avg fun z => avg fun x => ind (f z x = g)
       pair.1 ≤ truth ∧ truth ≤ pair.2 ∧ pair.2 - pair.1 = meanWidth P E

theorem certified (f : Z → (I → Bool) → G) (P : Z → Option (Sheet I G))
    (valid : ∀ z, Valid K (f z) (P z)) (E : Finset I) : Certified f P E :=
  ⟨fun z x g => sound (valid z) E x g, aggregate_sound P valid E⟩

/-- Count the candidate scans plus a complete reprint, not just the
number of entries that survive the integer minimization. -/
def cells (Z : Type*) [Fintype Z] (E : Finset I) := Fintype.card (Z × Exterior E)

def scans (Z : Type*) [Fintype Z] (E : Ω → Finset I) (i : Ω) :=
  (∑ w, cells Z (E w)) + cells Z (E i)

omit [Nonempty Ω] in
theorem counts {z d : ℕ} (hz : Fintype.card Z = 2^z) (E : Ω → Finset I)
    (size : ∀ i, (E i).card = d) (i : Ω) :
    cells Z (E i) = 2^(z+Fintype.card I-d) ∧
    scans Z E i = (Fintype.card Ω+1)*2^(z+Fintype.card I-d) := by
  have each (w) : cells Z (E w) = 2^(z+Fintype.card I-d) := by
    have ds := (size w).symm.trans_le (card_le_univ _)
    simp only [cells,Exterior,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_bool,hz,card_compl,size,← pow_add]
    congr 1; omega
  exact ⟨each i,by simp [scans,each,add_mul]⟩

theorem flags_bound (P : Z → Option (Sheet I G)) (E : Finset I) :
    flags P E ≤ cells Z E := by
  have t (z) (y : Exterior E) : flag (printCell E y (P z)) ≤ 1 := by
    cases printCell E y (P z) <;> simp [flag]
  unfold flags
  apply (sum_le_sum (fun z _ => sum_le_sum (fun y _ => t z y))).trans
  simp [cells]

section Scheduled
open GrowingErosion
variable {U : Type*} [Fintype U] [LinearOrder U] [Field J] {C l : ℕ} {a : ℝ}

abbrev Enumeration (C : ℕ) (a : ℝ) (nodes : Fin (GrowingErosion.q l) ↪ J) :=
  Order (FieldMenu.Kept nodes (GrowingErosion.h l)) (steps C a l)

abbrev Index (C : ℕ) (a : ℝ) (nodes : Fin (GrowingErosion.q l) ↪ J) :=
  Fin (Fintype.card (Trials nodes (GrowingErosion.h l) (steps C a l)))

def candidates (nodes : Fin (GrowingErosion.q l) ↪ J)
    (rank : J ≃ Fin (Fintype.card J)) (fit : Fintype.card J ≤ Fintype.card U)
    (ix : Enumeration C a nodes) (i : Index C a nodes) :=
  trimmed nodes rank fit (ix i)

variable (ok : Conditions C a l) (fieldSize : Fintype.card J = M l)
  (population : Fintype.card U = 2^l) (nodes : Fin (GrowingErosion.q l) ↪ J)
  (rank : J ≃ Fin (Fintype.card J)) (fit : Fintype.card J ≤ Fintype.card U)
  (ix : Enumeration C a nodes)

include ok fieldSize population in
theorem all_sizes (i : Index C a nodes) :
    (candidates nodes rank fit ix i).card = removed C a l := by
  have room : 2*(GrowingErosion.q l).choose 2 ≤ Fintype.card J := fieldSize.symm ▸ ok.collisions
  have space : removed C a l + Fintype.card J ≤ Fintype.card U := by
    rw [fieldSize,population]
    exact (Nat.add_le_add_right (rounded_size (s:=target C a l) ok.positive).1 _).trans ok.space
  exact trimmed_size nodes rank fit ok.degree room space (ix i)

include ok fieldSize in
theorem history_count :
    Fintype.card (Index C a nodes) ≤ 2^(removed C a l/8) := by
  have room : 2*(GrowingErosion.q l).choose 2 ≤ Fintype.card J := fieldSize.symm ▸ ok.collisions
  rw [Fintype.card_fin]
  apply (trimmed_count nodes ok.degree room (steps C a l)).2.2.trans
  have t : Fintype.card J ≤ 2^l := by
    rw [fieldSize]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ..)
  apply (Nat.pow_le_pow_left t _).trans
  rw [← pow_mul]
  have u := Nat.mul_le_mul_right (steps C a l) ok.cheap
  rw [Nat.mul_assoc,Nat.mul_assoc] at u
  apply Nat.pow_le_pow_right (by norm_num); unfold removed; omega

include ok fieldSize population in
/-- The field-generation and scanning counts both enter the exponential
saving. It suffices to scan every final column once and reprint the winner. -/
theorem scan_budget {z : ℕ} (hz : Fintype.card Z = 2^z) (i : Index C a nodes) :
    generation nodes (GrowingErosion.h l) (steps C a l) +
      scans Z (candidates nodes rank fit ix) i ≤ 2^(z + 2^l - target C a l/4) := by
  let d := removed C a l
  let n := z + 2^l
  let t : ℕ := 2^(n-d+d/8)
  have bounds : d ≤ target C a l ∧ target C a l < d + GrowingErosion.q l :=
    rounded_size ok.positive
  have ds : 2*d ≤ n := by
    have pool := ok.numbers.pool
    have space := ok.space
    unfold n; omega
  have frac : target C a l ≤ 2*d := by have := ok.scale; omega
  have ls : steps C a l ≤ d := Nat.le_mul_of_pos_left _ ok.positive
  have gen : generation nodes (GrowingErosion.h l) (steps C a l) ≤ t := by
    apply (build_cost ok fieldSize nodes).trans
    unfold t; rw [pow_add]
    exact Nat.mul_le_mul_right _ ((ls.trans (show d ≤ n-d by omega)).trans Nat.lt_two_pow_self.le)
  have scan : scans Z (candidates nodes rank fit ix) i ≤ 2*t := by
    rw [(counts hz _ (all_sizes ok fieldSize population nodes rank fit ix) i).2,population]
    have card := history_count ok fieldSize nodes
    have plus : Fintype.card (Index C a nodes)+1 ≤ 2*2^(d/8) := by
      change _ ≤ 2^(d/8) at card
      have ge : 1 ≤ (2:ℕ)^(d/8) := one_le_pow₀ (by norm_num)
      omega
    apply (Nat.mul_le_mul_right _ plus).trans_eq
    unfold t n; rw [pow_add]; ring
  have cap : 4*t ≤ 2^(n-target C a l/4) := by
    change 2^2*2^(n-d+d/8) ≤ _
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have := ok.large
    omega
  change _ ≤ 2^(n-target C a l/4)
  omega

include ok fieldSize population in
private theorem chosen_width [Nonempty (FieldMenu.Kept nodes (GrowingErosion.h l))]
    (A : Z → Sheet U G) (f : Z → (U → Bool) → G)
    (valid : ∀ z, Valid ((2^l)^C) (f z) (some (A z)))
    (mass : avg (fun z => weight (A z)) ≤ ((2:ℝ)^l)^a) :
    let E := candidates nodes rank fit ix
    let P := fun z => some (A z)
    meanWidth P (E (chosen P E)) ≤ error l/2 := by
  intro E P
  have room : 2*(GrowingErosion.q l).choose 2 ≤ Fintype.card J := fieldSize.symm ▸ ok.collisions
  have space : removed C a l + Fintype.card J ≤ Fintype.card U := by
    rw [fieldSize,population]
    exact (Nat.add_le_add_right (rounded_size (s:=target C a l) ok.positive).1 _).trans ok.space
  have hm : GrowingErosion.H C l ≤ Fintype.card J := fieldSize.symm ▸ ok.contained
  obtain ⟨_,_,sz,marg,head⟩ := FieldMenu.field_menu nodes ok.degree room
  let hd := GrowingErosion.H C l
  let Q := GrowingErosion.q l
  let degree := GrowingErosion.h l
  have menu : Menu (fun w : FieldMenu.Kept nodes degree => FieldMenu.cut nodes w)
      Q hd degree (ErosionRates.headPrice (Fintype.card J) Q hd degree) := by
    refine ⟨sz,fun i => ?_,fun A t => ?_⟩
    · rw [ErosionRates.prob_filter]; exact marg i
    · rw [ErosionRates.prob_filter]; exact head hd A t
  have kp : 1 ≤ ((2:ℕ)^l)^C := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have bound := complete_bound menu (by unfold ErosionRates.headPrice; positivity)
    ok.marks hm kp (first rank fit) (first_fresh rank fit) space ix f A valid
  apply bound.trans
  have paid := schedule_mass ok.positive ok.fits (dyadic_price ok.numbers kp ok.marks ok.positive)
    (mass.trans (budget_covers a l))
  rw [le_div_iff₀ (by norm_num)]
  unfold bill at paid
  unfold error
  unfold hd Q degree; rw [fieldSize]
  unfold steps target
  linarith only [paid]

/-- The witness for a supplied sheet printer is a minimum of *observable*
counts. No evaluation oracle for the covered function is needed. -/
structure Printed (z : ℕ) (A : Z → Sheet U G) (i : Index C a nodes) : Prop where
  smallest : ∀ k, flags (fun t => some (A t)) (candidates nodes rank fit ix i) ≤
    flags (fun t => some (A t)) (candidates nodes rank fit ix k)
  ties : ∀ k, flags (fun t => some (A t)) (candidates nodes rank fit ix k) =
    flags (fun t => some (A t)) (candidates nodes rank fit ix i) → i ≤ k
  cutSize : (candidates nodes rank fit ix i).card = removed C a l
  output : cells Z (candidates nodes rank fit ix i) = 2^(z+2^l-removed C a l)
  visits : generation nodes (GrowingErosion.h l) (steps C a l) +
    scans Z (candidates nodes rank fit ix) i ≤ 2^(z+2^l-target C a l/4)
  guarantee : ∀ f : Z → (U → Bool) → G,
    (∀ t, Valid ((2^l)^C) (f t) (some (A t))) →
    Certified f (fun t => some (A t)) (candidates nodes rank fit ix i) ∧
    (avg (fun t => weight (A t)) ≤ ((2:ℝ)^l)^a →
      meanWidth (fun t => some (A t)) (candidates nodes rank fit ix i) ≤ error l/2)

include ok fieldSize population in
theorem printed_winner {z : ℕ} (hz : Fintype.card Z = 2^z) (A : Z → Sheet U G) :
    ∃ i : Index C a nodes, Printed nodes rank fit ix z A i := by
  have room : 2*(GrowingErosion.q l).choose 2 ≤ Fintype.card J := fieldSize.symm ▸ ok.collisions
  have := FieldMenu.kept_nonempty nodes ok.degree room
  let E := candidates nodes rank fit ix
  let P := fun t => some (A t)
  let i := chosen P E
  have sizes := all_sizes ok fieldSize population nodes rank fit ix
  have entries := (counts hz E sizes i).1
  rw [population] at entries
  refine ⟨i,(optimal P E).1,(optimal P E).2,sizes i,entries,
    scan_budget ok fieldSize population nodes rank fit ix hz i,?_⟩
  intro f valid
  exact ⟨certified f P valid _,chosen_width ok fieldSize population nodes rank fit ix A f valid⟩

end Scheduled

open GrowingErosion

theorem width_limit : Tendsto (fun l => error l / 2) atTop (𝓝 0) := by
  simpa using error_zero.div_const 2

/-- All choices of a history order work. The field, nodes, and ranking
are supplied before the sheet family. The selected index is fixed before
the universal correctness assertion over covered functions. -/
theorem eventual_intervals (C : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop,
    ∃ (J : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
      (nodes : Fin (GrowingErosion.q l) ↪ J) (rank : J ≃ Fin (Fintype.card J)),
      Fintype.card J = M l ∧ Nonempty (Enumeration C a nodes) ∧
      ∀ (U : Type) (_ : Fintype U) (_ : LinearOrder U), Fintype.card U = 2^l →
      ∃ fit : Fintype.card J ≤ Fintype.card U,
      ∀ (Z : Type) (_ : Fintype Z) (z : ℕ), Fintype.card Z = 2^z →
      ∀ (ix : Enumeration C a nodes) (G : Type) (A : Z → Sheet U G),
        ∃ i : Index C a nodes, Printed nodes rank fit ix z A i := by
  filter_upwards [eventual_conditions C ap al,eventually_ge_atTop 2] with l ok lp
  obtain ⟨J,field,fin,e⟩ := available lp
  have room : 2*(GrowingErosion.q l).choose 2 ≤ Fintype.card J := e.symm ▸ ok.collisions
  obtain ⟨nodes⟩ := FieldMenu.nodes_exist (I:=J) room
  let rank := Fintype.equivFin J
  refine ⟨J,field,fin,inferInstance,nodes,rank,e,⟨(Fintype.equivFin _).symm⟩,?_⟩
  intro U finU ord pop
  have fit : Fintype.card J ≤ Fintype.card U := by
    rw [e,pop]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ..)
  exact ⟨fit,fun _ _ _ hz ix _ A => printed_winner ok e pop nodes rank fit ix hz A⟩

/-- A realized width allows the population, alphabet, outer assignments,
and printed sheets to vary arbitrarily with the length. -/
def Realized (C : ℕ) (a : ℝ) (l : ℕ) (w : ℝ) : Prop :=
  ∃ (J U Z G : Type) (_ : Field J) (_ : Fintype J) (_ : DecidableEq J)
    (_ : Fintype U) (_ : LinearOrder U) (_ : Fintype Z)
    (nodes : Fin (GrowingErosion.q l) ↪ J) (rank : J ≃ Fin (Fintype.card J))
    (fit : Fintype.card J ≤ Fintype.card U) (ix : Enumeration C a nodes)
    (_ : Nonempty (FieldMenu.Kept nodes (GrowingErosion.h l)))
    (A : Z → Sheet U G) (f : Z → (U → Bool) → G),
    Fintype.card J = M l ∧ Fintype.card U = 2^l ∧
    (∀ t, Valid ((2^l)^C) (f t) (some (A t))) ∧
    avg (fun t => weight (A t)) ≤ ((2:ℝ)^l)^a ∧
    let P := fun t => some (A t)
    let E := candidates nodes rank fit ix
    w = meanWidth P (E (chosen P E))

theorem actual_width_limit {C : ℕ} {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) (w : ℕ → ℝ)
    (tables : ∀ᶠ l : ℕ in atTop, Realized C a l (w l)) :
    Tendsto w atTop (𝓝 0) := by
  have both : ∀ᶠ l in atTop, 0 ≤ w l ∧ w l ≤ error l/2 := by
    filter_upwards [tables,eventual_conditions C ap al] with l t ok
    obtain ⟨J,U,Z,G,field,fin,de,fu,ord,fz,nodes,rank,fit,ix,ne,A,f,sz,pop,valid,mass,eq⟩ := t
    rw [eq]
    refine ⟨?_,chosen_width ok sz pop nodes rank fit ix A f valid mass⟩
    rw [normalized _ _ rfl]; positivity
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds width_limit
    (both.mono fun _ t => t.1) (both.mono fun _ t => t.2)

/-- For polynomial per-visit costs, `n ≤ N^D` converts the common
enumeration budget into the promised saving on the full input length.
The running time of an external list printer is not inferred from validity. -/
theorem charged_visits (C R D : ℕ) {a : ℝ} (ap : 0 ≤ a) (al : a < 1/2) :
    ∀ᶠ l : ℕ in atTop, ∀ (n visits unitCost : ℕ), 2^l ≤ n → n ≤ (2^l)^D →
      visits ≤ 2^(n-target C a l/4) → unitCost ≤ n^R →
      unitCost*visits ≤ 2^(n-target C a l/8) := by
  filter_upwards [polynomial_overhead C R D ap al] with l p
  exact fun n _ _ low high v u => (Nat.mul_le_mul u v).trans (p n low high)

#check actual_width_limit
#print axioms actual_width_limit
#check charged_visits
#print axioms charged_visits
#check Printed
#check certified
#print axioms certified
#check printed_winner
#print axioms printed_winner
#check width_limit
#print axioms width_limit
#check eventual_intervals
#print axioms eventual_intervals
#check flags_bound
#print axioms flags_bound
#check selected_bound
#print axioms selected_bound
#check complete_bound
#print axioms complete_bound
#check scan_budget
#print axioms scan_budget
end LeakyCovers.IteratedIntervals
