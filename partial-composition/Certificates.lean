module
public import ScaleBounds
@[expose] public section
namespace PartialComposition.Secret.Printed
open Finset
variable {h N : ℕ}

def scale (h N : ℕ) := Nat.findGreatest (fun n => n^(h+9)≤N) N

def threshold (h : ℕ) := start h^(h+9)

theorem scale_lower (a : threshold h≤N) : start h≤scale h N :=
  Nat.le_findGreatest ((Nat.le_self_pow (by omega : h+9≠0) _).trans a) a

theorem scale_pos (a : threshold h≤N) : 0<scale h N :=
  lt_of_lt_of_le (by decide) ((large h).trans (scale_lower a))

theorem scale_fits (h N : ℕ) : scale h N^(h+9)≤N := by
  exact Nat.findGreatest_spec (P:=fun n => n^(h+9)≤N) (Nat.zero_le N) (by simp)

theorem scale_max (h N : ℕ) : N<(scale h N+1)^(h+9) := by
  by_contra! l
  exact Nat.findGreatest_is_greatest (P:=fun n => n^(h+9)≤N) (n:=N) (Nat.lt_succ_self _)
    ((Nat.le_self_pow (by omega : h+9≠0) _).trans l) l

/-- The only input parameters are the fixed iteration count and the desired
number of input bits. Unused coordinates are omitted from all conjunctions. -/
def emit (h N : ℕ) (a : threshold h≤N) : Printed N :=
  let _ : NeZero (scale h N) := NeZero.of_pos (scale_pos a)
  (generate h (scale h N) h).pad ((fits (scale_lower a) le_rfl).trans (scale_fits h N))

theorem emit_bounds (a : threshold h≤N) :
    (emit h N a).width=widthAt h h ∧ (emit h N a).size≤N^exponent h h ∧
    scale h N^h ≤ bdeg (emit h N a).family.promise := by
  let _ : NeZero (scale h N) := NeZero.of_pos (scale_pos a)
  let n := scale h N
  have u := scale_lower a; have l := scale_pos a; have k := scale_fits h N
  have b : n≤N := Nat.findGreatest_le _
  have s := (large h).trans u
  have j : n^4≤N := (Nat.pow_le_pow_right l (by omega : 4≤h+9)).trans k
  refine ⟨dimension h n h,length h n h N (by unfold n at b; omega) j (fun i v =>
    (slots_fit u v.le).trans k),?_⟩
  have e := hard u (le_refl h)
  exact Family.full _ (Family.remap_hard _ e (Fin.castLEEmb ((fits u le_rfl).trans k)) le_rfl)

theorem rate {ε : ℝ} (t : 0<ε) (v : ε<1) (k : 9/ε<(h:ℝ)) (a : threshold h≤N) :
    ((2:ℝ)^h)⁻¹*(N:ℝ)^(1-ε)≤((scale h N^h:ℕ):ℝ) := by
  have s := scale_pos a
  have b : (1:ℝ)≤scale h N := by exact_mod_cast s
  have c : (N:ℝ) ≤ (2*(scale h N:ℝ))^(h+9) := by
    exact_mod_cast (scale_max h N).le.trans (Nat.pow_le_pow_left (by omega : scale h N+1≤2*scale h N) (h+9))
  rw [Nat.cast_pow,inv_mul_le_iff₀ (by positivity),← mul_pow]
  apply (Real.rpow_le_rpow (Nat.cast_nonneg _) c (by linarith : 0≤1-ε)).trans
  rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast _ h]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  have y := (div_lt_iff₀ t).mp k; push_cast; nlinarith

noncomputable def signedList (P : Printed N) (x : Cube (Fin N)) :=
  ∑ w ∈ P.terms,sgn (P.family.color w)*∏ j,if x (P.family.key w j) then (1:ℝ) else 0

theorem unique_iff (P : Printed N) (x : Cube (Fin N)) (b : Bool) :
    P.family.promise x=some b ↔ ∃ w ∈ P.terms,(∀ j,x (P.family.key w j)=true) ∧ P.family.color w=b ∧
      ∀ v ∈ P.terms,(∀ j,x (P.family.key v j)=true) → v=w := by
  rw [Family.legal]; simp only [Family.Unique,Family.Hits,terms,mem_filter,mem_univ,true_and,and_imp,and_assoc]

theorem exact_signed (P : Printed N) : Deg (ordinary (Fin N)).coord P.width P.signedList ∧
    ∀ x b,P.family.promise x=some b → P.signedList x=sgn b := by
  have e : P.signedList=P.family.signed := by
    funext x; unfold signedList terms Family.signed; rw [sum_filter]
  rw [e]; exact P.family.exact_degree

/-- For each fixed error in the exponent, `emit` is an explicit finite list
on exactly N bits. Even the unfiltered enumeration has polynomial size. -/
theorem certificates (ε : ℝ) (t : 0<ε) (v : ε<1) :
    ∃ h w c : ℕ,∃ α : ℝ,0<α ∧ ∀ N (a : threshold h≤N),
      let P := emit h N a
      P.width=w ∧ P.terms.card≤P.size ∧ P.size≤N^c ∧
      (∀ x b,P.family.promise x=some b ↔ ∃ u ∈ P.terms,(∀ i,x (P.family.key u i)=true) ∧
        P.family.color u=b ∧ ∀ z ∈ P.terms,(∀ i,x (P.family.key z i)=true) → z=u) ∧
      α*(N:ℝ)^(1-ε)≤(bdeg P.family.promise:ℝ) ∧
      Deg (ordinary (Fin N)).coord w P.signedList ∧
      ∀ x b,P.family.promise x=some b → P.signedList x=sgn b := by
  obtain ⟨h,k⟩ := exists_nat_gt (9/ε)
  refine ⟨h,widthAt h h,exponent h h,((2:ℝ)^h)⁻¹,by positivity,fun N a => ?_⟩
  obtain ⟨d,e,u⟩ := emit_bounds a
  refine ⟨d,card_le_univ _,e,unique_iff _,(rate t v k a).trans (by exact_mod_cast u),?_⟩
  rw [← d]; exact exact_signed _

#print axioms certificates
#print axioms emit_bounds
#print axioms exact_signed
end PartialComposition.Secret.Printed
