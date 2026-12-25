module
public import ThreeCommon
public import ThreePort
public import ThreeSurgery
public import ThreeUpper

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {x y z : Point I} {L : List (Gate I)}

private theorem primary_type {g : Gate I} (eq : g.val x = g.val y)
    (h : HasType [g] x y z) : ∃ i, Branch x y z i := by
  obtain ⟨f, hf, ne, same⟩ := h
  rcases hf with ⟨_,e⟩ | ⟨i,b,e⟩ | ⟨a,mem,b,e⟩
  · exact (ne ((e x).trans (e y).symm)).elim
  · rw [e,e] at ne same
    exact ⟨i, fun h => ne (Bool.xor_left_inj.mpr h), Bool.xor_left_inj.mp same⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact (ne ((e x).trans ((Bool.xor_left_inj.mpr eq).trans (e y).symm))).elim

private theorem star_size [Fintype I] (h : Star x y z) : 3 ≤ Fintype.card I := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := h
  unfold Branch at hi hj hk
  have ij : i ≠ j := by grind
  have ik : i ≠ k := by grind
  have jk : j ≠ k := by grind
  simpa [ij,ik,jk] using card_le_univ ({i,j,k} : Finset I)

private theorem base [Fintype I] (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (out : Avail L (triple x y z)) (small : Fintype.card I ≤ 2) :
    2 * Fintype.card I + (if Rich L x y z then 1 else 0) ≤ L.length + 3 := by
  have nf := triple_not_avail_nil x y z xy xz yz
  cases L with
  | nil => exact (nf out).elim
  | cons g T =>
    cases T with
    | cons a T => simp only [List.length_cons]; split <;> omega
    | nil =>
      have sign : Signed (triple x y z) g.val := by
        rcases out with c | p | ⟨a,mem,e⟩
        · exact (nf (.inl c)).elim
        · exact (nf (.inr (.inl p))).elim
        · rwa [List.mem_singleton.mp mem] at e
      obtain ⟨b,e⟩ := sign
      have eq : g.val x = g.val y ∧ g.val y = g.val z := by
        exact ⟨Bool.xor_left_inj.mp ((e x).symm.trans ((by simp [triple] :
            triple x y z x = triple x y z y).trans (e y))),
          Bool.xor_left_inj.mp ((e y).symm.trans ((by simp [triple] :
            triple x y z y = triple x y z z).trans (e z)))⟩
      have no : ¬ Rich [g] x y z := by
        rintro ⟨a,c,d⟩
        have big := star_size (x:=x) (y:=y) (z:=z) ⟨primary_type eq.1 a,
          primary_type eq.2 c, primary_type (eq.1.trans eq.2).symm d⟩
        omega
      simp only [no, ↓reduceIte, List.length_cons, List.length_nil]; omega

/-- The extra gate is forced even when the third type first occurs internally. -/
theorem trace_lower {I : Type} [Fintype I] {x y z : Point I} {L : List (Gate I)}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pr : Program L) (out : Avail L (triple x y z)) :
    Fintype.card I + spanSize x y z + (if Rich L x y z then 1 else 0) ≤ L.length + 3 := by
  by_cases minimal : ∀ M : List (Gate I), Program M → Avail M (triple x y z) → L.length ≤ M.length
  · by_cases full : Full x y z
    · have span : spanSize x y z = Fintype.card I := by
        unfold spanSize
        rw [filter_true_of_mem (fun i _ => full i), card_univ]
      by_cases big : 3 ≤ Fintype.card I
      · by_cases cheap : L.length + 3 ≤ 2 * Fintype.card I
        · obtain ⟨i,safe,one⟩ := single_safe xy xz yz pr out minimal full big cheap
          obtain ⟨a,b,c,M,ab,ac,bc,prog,ans,step⟩ := single_surgery xy xz yz pr out full i safe one
          rcases step with ⟨short,limit,keep⟩ | ⟨size,less,same,keep⟩
          · have ih := trace_lower ab ac bc prog ans
            split_ifs at ih ⊢ <;> first | omega | (exfalso; apply ‹¬ Rich M a b c›; exact keep (by omega) ‹_›)
          · have ih := trace_lower ab ac bc prog ans
            split_ifs at ih ⊢ <;> first | omega | tauto
        · split <;> omega
      · have h := base xy xz yz out (by omega)
        omega
    · obtain ⟨J,inst,a,b,c,M,ab,ac,bc,prog,ans,short,dim,span,keep⟩ := pin_common xy xz yz pr out full
      have ih := trace_lower ab ac bc prog ans
      split_ifs at ih ⊢ <;> first | omega | tauto
  · push Not at minimal
    obtain ⟨M,prog,ans,short⟩ := minimal
    have ih := trace_lower xy xz yz prog ans
    split_ifs at ih ⊢ <;> omega
termination_by (L.length, varying x y z L)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (by omega) | (rw [size]; exact Prod.Lex.right _ less)

/-- Arbitrary binary operations, shared intermediates, free signs and constants. -/
theorem exact_price [Fintype I] (x y z : Point I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (s : ℕ) : Fits (triple x y z) s ↔ price x y z ≤ s := by
  constructor
  · rintro ⟨L,pr,out,cost⟩
    have bound := trace_lower xy xz yz pr out
    have keep : Star x y z → Rich L x y z := by
      rintro ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩
      have av (u : I) : Avail L (input u) := .inr (.inl ⟨u,Signed.refl _⟩)
      exact ⟨⟨_,av i,hi⟩,⟨_,av j,hj⟩,⟨_,av k,hk⟩⟩
    unfold price
    by_cases h : Star x y z
    · have := star_size h
      rw [ite_eq_left (keep h)] at bound
      rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  · intro cost
    obtain ⟨L,pr,out,bound⟩ := upper x y z xy yz xz.symm
    exact ⟨L,pr,out,bound.trans cost⟩

/-- At the smaller budget, no intermediate wire can supply the missing column. -/
theorem equality_rigid [Fintype I] (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pr : Program L) (out : Avail L (triple x y z))
    (tight : L.length + 3 = Fintype.card I + spanSize x y z) : ¬ Rich L x y z := by
  intro h
  have bound := trace_lower xy xz yz pr out
  rw [ite_eq_left h] at bound
  omega

/-- The coordinate interval between `y` and `z` in the Boolean cube. -/
def Between (x y z : Point I) : Prop := ∀ i, y i = z i → x i = y i

theorem interval_iff (x y z : Point I) :
    ¬ Star x y z ↔ Between x y z ∨ Between y z x ∨ Between z x y := by
  have one (a b c : Point I) : (∃ i, Branch a b c i) ↔ ¬ Between a b c := by
    constructor
    · rintro ⟨i,ne,eq⟩ between
      exact ne (between i eq)
    · intro outside
      by_contra none
      exact outside (fun i eq => by
        by_contra ne
        exact none ⟨i,ne,eq⟩)
  rw [Star, one, one, one]
  tauto

#check interval_iff
#print axioms interval_iff
#check equality_rigid
#print axioms equality_rigid
#check trace_lower
#print axioms trace_lower
#check exact_price
#print axioms exact_price
end
end ThreePoint
