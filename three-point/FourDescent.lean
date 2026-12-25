module
public import FourEdges

@[expose] public section
namespace ThreePoint.Four
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {X Y : Rows I} {i : I} {L M : List (Gate I)}
  {T : Point I → Point I} {w f : Wire I}

theorem fee_mono {U V : Finset Tag} (sub : U ⊆ V) : fee U ≤ fee V := by
  have a := card_le_card sub
  have b := card_le_card (filter_subset_filter (fun t => oddTag t = true) sub)
  unfold fee; omega

theorem fee_one {U V : Finset Tag} {t : Tag} (sub : U ⊆ insert t V) : fee U ≤ fee V + 1 := by
  have a := (card_le_card sub).trans (card_insert_le _ _)
  have b : (U.filter fun j => oddTag j).card ≤ (V.filter fun j => oddTag j).card + 1 := by
    refine le_trans (card_le_card ?_) (card_insert_le t _)
    intro j hj
    obtain ⟨m,p⟩ := mem_filter.mp hj
    exact mem_insert.mpr ((mem_insert.mp (sub m)).imp_right fun h => mem_filter.mpr ⟨h,p⟩)
  unfold fee; omega

theorem lost_one {w : Wire I} (h : ∀ f, Avail L f → ¬ Signed f w → Avail M f) :
    fee (types X L) ≤ fee (types X M) + 1 := by
  apply fee_one (t := tag X w)
  intro t ht
  obtain ⟨_,nz,f,af,rfl⟩ := mem_filter.mp ht
  by_cases e : Signed f w
  · exact mem_insert.mpr (.inl (signed_tag X e))
  exact mem_insert_of_mem (mem_types X (h _ af e) nz)

private theorem sim_types (sim : surSim i T L M) :
    types X L ⊆ insert (tag X (input i)) (types (T ∘ X) M) := by
  intro t ht
  obtain ⟨_,nz,f,af,rfl⟩ := mem_filter.mp ht
  by_cases e : Signed f (input i)
  · exact mem_insert.mpr (.inl (signed_tag X e))
  obtain ⟨g,ag,eq⟩ := sim _ af e
  have same : tag (T ∘ X) g = tag X f := by simp [tag,norm,eq]
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,nz,g,ag,same⟩)

variable [Fintype I]

def bill (X : Rows I) (L : List (Gate I)) : ℕ := (spanCols X).card + fee (types X L)

def Descent (X : Rows I) (L : List (Gate I)) : Prop :=
  ∃ (Y : Rows I) (M : List (Gate I)), Function.Injective Y ∧ Program M ∧ Avail M (indicator Y) ∧
    ((M.length + 1 = L.length ∧ bill X L ≤ bill Y M + 1) ∨
     (M.length = L.length ∧ varying Y M < varying X L ∧ bill X L ≤ bill Y M))

private theorem shear_bill (nz : tag X (input i) ≠ zero) (off : ∀ u, surOff i u (T u))
    (p : Bool → Bool) (shift : ∀ u, T u i = (u i ^^ p (w u)))
    (fixed : ∀ u, w (T u) = w u) (aw : Avail M w) (sim : surSim i T L M) :
    bill X L ≤ bill (T ∘ X) M + 1 := by
  have sub : spanCols X ⊆ insert i (spanCols (T ∘ X)) := by
    intro j hj
    by_cases ne : j = i
    · exact mem_insert.mpr (.inl ne)
    have eq : tag (T ∘ X) (input j) = tag X (input j) := by
      simp only [tag, Function.comp_apply, input, ← off _ _ ne]
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,eq.symm ▸ (mem_filter.mp hj).2⟩)
  have s := sim_types (X := X) sim
  unfold bill
  by_cases hit : i ∈ spanCols (T ∘ X)
  · rw [insert_eq_of_mem hit] at sub
    have := fee_one s
    have := card_le_card sub
    omega
  have constant : ∀ j, T (X j) i = T (X 0) i := by
    apply (tag_zero (T ∘ X) (input i)).mp
    by_contra h
    exact hit (mem_filter.mpr ⟨mem_univ _,h⟩)
  let q := fun b => T (X 0) i ^^ p b
  have recov (j) : q (w (T (X j))) = X j i := by
    unfold q; rw [fixed, ← constant j, shift]; simp
  have restored : tag X (input i) ∈ types (T ∘ X) M := by
    have eq : tag (T ∘ X) (fun u => q (w u)) = tag X (input i) := by
      simp only [tag, Function.comp_apply, recov, input]
    rw [← eq]
    exact mem_types _ (surUnary aw q) (eq.symm ▸ nz)
  rw [insert_eq_of_mem restored] at s
  have := fee_mono s
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

private theorem shear_output (off : ∀ u, surOff i u (T u))
    (p : Bool → Bool) (shift : ∀ u, T u i = (u i ^^ p (w u)))
    (fixed : ∀ u, w (T u) = w u) (af : Avail M f) (agree : ∀ u, f (T u) = indicator X u) :
    Function.Injective T ∧ Avail M (indicator (T ∘ X)) := by
  have inv : Function.Involutive T := by
    intro u
    symm
    apply surExt (i := i) (fun j h => (off u j h).trans (off (T u) j h))
    rw [shift, fixed, shift]; simp
  have eq : indicator (T ∘ X) = f := by
    funext v
    obtain ⟨u,rfl⟩ := inv.surjective v
    rw [agree]; simp [indicator,inv.injective.eq_iff]
  exact ⟨inv.injective,eq.symm ▸ af⟩

omit [Fintype I] in
private theorem mask_output (sim : surSim i T L M) (pm : Program M) (aw : Avail M w)
    (af : Avail M f) (agree : ∀ u, f (T u) = indicator X u)
    (enable : Bool → Prop) (pos : ∀ j, enable (w (X j))) (fixed : ∀ u, enable (w u) → T u = u) :
    ∃ k : Gate I, Program (k :: M) ∧ Avail (k :: M) (indicator X) ∧
      varying X (k :: M) = varying X M ∧ types X L ⊆ types X (k :: M) := by
  let k : Gate I := ⟨f,w,fun a b => a && decide (enable b)⟩
  have eq : k.val = indicator X := by
    funext u
    change (f u && decide (enable (w u))) = _
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true,decide_eq_true_eq]
    have same (h : enable (w u)) : f u = indicator X u := by simpa only [fixed _ h] using agree u
    constructor
    · exact fun ⟨a,b⟩ => (same b).symm.trans a
    intro h
    have en : enable (w u) := by
      obtain ⟨j,rfl⟩ := of_decide_eq_true h
      exact pos j
    exact ⟨(same en).trans h,en⟩
  refine ⟨k,.cons pm af aw,.inr (.inr ⟨k,List.mem_cons_self,eq ▸ Signed.refl _⟩),?_,?_⟩
  · have z : tag X k.val = zero := (tag_zero _ _).mpr (by simp [eq, fixed_output])
    simp [varying, z]
  · have ext : surSim i T L (k :: M) := by
      intro h av ns
      obtain ⟨g,a,e⟩ := sim h av ns
      exact ⟨g,surKeep a k,e⟩
    have same : T ∘ X = X := funext fun j => fixed _ (pos j)
    have sub := sim_types (X := X) ext
    rw [same] at sub
    intro t ht
    rcases mem_insert.mp (sub ht) with h | h
    · subst t; exact mem_types X (surInput _ i) (mem_filter.mp ht).2.1
    exact h

/-- A sole-use primary either earns an edge credit, or the program descends. -/
theorem sole (inj : Function.Injective X) (pr : Program L) (out : Avail L (indicator X))
    (nz : tag X (input i) ≠ zero) (one : Single L i) :
    Descent X L ∨ (UniqueAt X i ∧ Discount (types X L) (tag X (input i))) := by
  obtain ⟨P,g,Q,rfl,ap,aq,port⟩ := one
  obtain ⟨w,op,aw,indep,gate⟩ := surGate (surTail pr) aq port
  let s := op false (w (X 0))
  let T : Point I → Point I := fun u j => if j = i then g.val u ^^ s else u j
  have off (u) : surOff i u (T u) := fun j hj => by simp [T,hj]
  have hit (u) : (T u i ^^ s) = g.val u := by simp [T]
  obtain ⟨M,pm,len,keep,sim,less⟩ := surReplay pr ap aq off s hit
  have ns := not_signed X nz
  obtain ⟨f,af,agree⟩ := sim _ out ns
  let enable := fun b => op false b ≠ op true b
  have shift (u) (h : enable (w u)) : T u i = (u i ^^ (op false (w u) ^^ s)) := by
    simp only [T, ite_true, gate, surBool (fun a => op a (w u)) h (u i), Bool.xor_assoc]
  by_cases all : ∀ b, enable b
  · have fixed (u) := (indep (off u)).symm
    obtain ⟨inv,ans⟩ := shear_output off (fun b => op false b ^^ s) (fun u => shift u (all _)) fixed af agree
    have bill_le := shear_bill nz off (fun b => op false b ^^ s)
      (fun u => shift u (all _)) fixed (keep _ aw) sim
    exact .inl ⟨_,M,inv.comp inj,pm,ans,.inl ⟨len,bill_le⟩⟩
  by_cases pos : ∀ j, enable (w (X j))
  · obtain ⟨b,disabled⟩ := not_forall.mp all
    have fixed (u) (h : enable (w u)) : T u = u := by
      have same : w u = w (X 0) := by
        have a : w u ≠ b := fun e => disabled (e ▸ h)
        have c : w (X 0) ≠ b := fun e => disabled (e ▸ pos 0)
        cases b <;> simp_all only [Bool.not_eq_true, Bool.not_eq_false]
      symm; apply surExt (off u); rw [shift u h,same]; simp [s]
    have gv : tag X g.val ≠ zero := by
      intro h
      apply nz
      apply (tag_zero _ _).mpr
      intro j
      have a := (tag_zero _ _).mp h j
      rw [← hit, ← hit (X 0), fixed _ (pos j), fixed _ (pos 0), Bool.xor_left_inj] at a
      exact a
    have dec := less (fun v => decide (tag X v ≠ zero)) (decide_eq_true gv) (by
      intro u v e
      have ev (j) : v (X j) = u (X j) := by simpa only [fixed _ (pos j)] using e (X j)
      exact congrArg (fun t : Tag => decide (t ≠ zero)) (show tag X v = tag X u by simp only [tag,norm,ev]))
    obtain ⟨k,pk,ans,count,sub⟩ := mask_output sim pm (keep _ aw) af agree enable pos fixed
    exact .inl ⟨X,k :: M,inj,pk,ans,.inr ⟨len,count.trans_lt dec,Nat.add_le_add_left (fee_mono sub) _⟩⟩
  obtain ⟨a,disabled⟩ := not_forall.mp pos
  have aw' : Avail (P ++ g :: Q) w := by
    rcases aw with h | h | ⟨k,m,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr ⟨k,by simp [m],h⟩)
  obtain ⟨uniq,_,credit⟩ := disabled_edges inj out ns aw' indep a (by
    intro j same v av hv
    obtain ⟨u,_,e⟩ := sim v av hv
    rw [← e, ← e (flip i (X j))]
    apply congrArg u
    apply surExt (i := i) (fun k hk => (off _ k hk).symm.trans ((flip_off i _ k hk).trans (off _ k hk)))
    have stop : op false (w (X a)) = op true (w (X a)) := not_not.mp disabled
    have con (b) : op b (w (X a)) = op true (w (X a)) := by cases b; exact stop; rfl
    simp only [T, ite_true, gate, ← indep (flip_off i (X j)), same, con])
  exact .inr ⟨uniq, credit.elim Or.inl And.right⟩

#check sole
#print axioms sole
end
end ThreePoint.Four
