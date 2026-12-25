module
public import ExactBuild
public import OrbitPad
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil.Stair
open Classical Finset OrbitRows
variable {n m k b h : ℕ} {F : Type} [Field F]
local instance (priority := high) (n : ℕ) : DecidableEq (Fin n) := fun _ _ => propDecidable _

/-- Twice the two exponents of Theorem 15. -/
def power (m u : ℕ) := (6 + 3*u)*2^m - 2

private theorem even_bound {Y : Fin n → Type} [∀ i, Fintype (Y i)]
    (fit : 2*m+2 ≤ n) (big : ∀ i : Fin n, i.val < 2 → k^2 ≤ Fintype.card (Y i))
    (sizes : ∀ i ∈ prefixSet n m, 2 ≤ i.val → width k m h i.val ≤ Fintype.card (Y i)) :
    k ^ power m 0 ≤ volume Y (prefixSet n m) := by
  induction m generalizing h with
  | zero =>
    rw [first (by omega),volume,prod_insert (by simp [Fin.ext_iff]),prod_singleton,
      show power 0 0 = 2+2 by rfl,pow_add]
    exact Nat.mul_le_mul (big _ (by simp)) (big _ (by simp))
  | succ m ih =>
    let i : Fin n := ⟨2*m+2,by omega⟩
    let j : Fin n := ⟨2*m+3,by omega⟩
    have prev := ih (h := h*2) (by omega) (by
      intro z hz h2
      have below := (mem_filter.mp hz).2
      simpa only [width,ite_eq_right (show z.val ≠ 2*m+2 by omega),
        ite_eq_right (show z.val ≠ 2*m+3 by omega)] using sizes z (by simp [prefixSet]; omega) h2)
    have l : side k m ≤ Fintype.card (Y i) := by
      simpa [width,i] using sizes i (by simp [prefixSet,i]) (by simp [i])
    have r : side k m + 1 ≤ Fintype.card (Y j) := by
      simpa [width,j] using sizes j (by simp [prefixSet,j]; omega) (by simp [j])
    have stepPow : power (m+1) 0 = 3*2^m + (3*2^m + power m 0) := by
      unfold power
      rw [pow_succ]
      have : 0 < 2^m := by positivity
      omega
    rw [step (by omega),volume_insert (by simp [prefixSet,Fin.ext_iff]),
      volume_insert (by simp [prefixSet]),stepPow,pow_add,pow_add]
    exact Nat.mul_le_mul ((side_lower k m).trans l)
      (Nat.mul_le_mul ((side_lower k m).trans (Nat.le_of_succ_le r)) prev)

private theorem one_point (F : Type) [Field F] (n : ℕ) : Critical (fun _ : Fin n => Unit) 0 F := by
  let x : Fin n → Unit := fun _ => ()
  let D : Empty → Finset (Fin n) := fun e => e.elim
  refine ⟨Empty,inferInstance,D,0,LinearMap.proj x,by simp,fun e => e.elim,fun e => e.elim,?_,?_⟩
  · ext f
    constructor
    · rintro ⟨u,_,rfl⟩; simp [LinearMap.mem_ker,eval]
    · intro hz
      refine ⟨0,fun e => e.elim,?_⟩
      funext y
      rw [Subsingleton.elim y x]
      simpa [eval] using (show f x = 0 from hz)
  · intro u _
    apply proper_of_charge
    simp [charge,volume]

/-- The two singleton stages need not be counted as independent equations.
Pad them separately by transporting the universal obstruction. -/
private theorem pad_two {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (hn : 2 ≤ n) (p : Critical X b F) (t : ℕ) :
    ∃ (Y : Fin n → Type) (_ : ∀ i, Fintype (Y i)), Critical Y (b+t+t) F ∧
      (∀ i, Fintype.card (X i) ≤ Fintype.card (Y i)) ∧
      ∀ i : Fin n, i.val < 2 → t ≤ Fintype.card (Y i) := by
  obtain ⟨K,fK,D,g,φ,len,ne,hg,eq,proper⟩ := p
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨U,fu,nu,sz,u,ψ,hu,eq',pr⟩ := pad i t hg eq proper
  obtain ⟨Y,fy,_,sy,v,χ,hv,eq'',pr'⟩ := pad j t hu eq' pr
  refine ⟨Y,fy,⟨_,_,_,v,χ,?_,?_,hv,eq'',pr'⟩,?_,?_⟩
  · simp only [Fintype.card_sum,Fintype.card_fin]; omega
  · rintro ((l|l)|l)
    · exact ne l
    · exact singleton_nonempty _
    · exact singleton_nonempty _
  · intro l; rw [sy,sz]; omega
  · intro l hl; rw [sy,sz]
    have e : l = i ∨ l = j := by simp only [Fin.ext_iff,i,j]; omega
    rcases e with rfl|rfl <;> simp
    omega

theorem construction (F : Type) [Field F] (hk : 0 < k) {u : ℕ} (hu : u ≤ 1)
    (hn : n = 2*m+2+u) :
    ∃ (Y : Fin n → Type) (_ : ∀ i, Fintype (Y i)),
      Critical Y ((fee m+3)*k^2) F ∧ k ^ power m u ≤ volume Y univ := by
  have fit : 2*m+2 ≤ n := by omega
  let w (i : Fin n) := if i.val < 2*m+2 then width k m 1 i.val else side k m
  have thin : ∃ (X : Fin n → Type) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, Nonempty (X i)),
      Critical X ((fee m + 1)*k^2) F ∧ ∀ i : Fin n, 2 ≤ i.val → w i ≤ Fintype.card (X i) := by
    by_cases small : n = 2
    · obtain ⟨K,fK,D,g,φ,len,rest⟩ := one_point F n
      exact ⟨_,inferInstance,inferInstance,⟨K,fK,D,g,φ,by omega,rest⟩,fun i h => by omega⟩
    let X (i : Fin n) := Fin (w i)
    have pos (i : Fin n) : 0 < w i := by
      unfold w; split
      · exact width_pos hk m 1 i.val (by decide)
      · unfold side; omega
    let x : Tuple X := fun i => ⟨0,pos i⟩
    have p := build (F := F) (H := Unit) x hk (by omega) fit (by
      intro i hi; simp only [X,Fintype.card_fin,w,ite_eq_left (mem_filter.mp hi).2,Fintype.card_unit])
    rw [Fintype.card_unit,one_mul] at p
    refine ⟨X,inferInstance,fun i => ⟨x i⟩,?_,fun i _ => (Fintype.card_fin _).symm.le⟩
    rw [add_mul,one_mul]
    rcases show u = 0 ∨ u = 1 by omega with rfl|rfl
    · rw [show prefixSet n m = univ by ext l; simp [prefixSet]; omega] at p
      obtain ⟨K,fK,D,g,φ,len,rest⟩ := p.close
      exact ⟨K,fK,D,g,φ,by omega,rest⟩
    · let i : Fin n := ⟨2*m+2,by omega⟩
      exact p.odd (i := i) (by simp [i,prefixSet])
        (by ext l; simp [prefixSet,i,Fin.ext_iff]; omega)
        (by change Fintype.card (Fin (w i)) = _; rw [Fintype.card_fin]; simp [w,i,side])
  obtain ⟨X,fx,nx,p,sz⟩ := thin
  obtain ⟨Y,fy,crit,grow,big⟩ := pad_two (by omega) p (k^2)
  rw [show (fee m+3)*k^2 = (fee m+1)*k^2 + k^2 + k^2 by ring]
  refine ⟨Y,fy,crit,?_⟩
  have lower (i : Fin n) (h : 2 ≤ i.val) := (sz i h).trans (grow i)
  have prev := even_bound (h := 1) fit big (by
    intro i hi h
    simpa only [w,ite_eq_left (mem_filter.mp hi).2] using lower i h)
  rcases show u = 0 ∨ u = 1 by omega with rfl|rfl
  · rwa [show prefixSet n m = univ by ext l; simp [prefixSet]; omega] at prev
  · let i : Fin n := ⟨2*m+2,by omega⟩
    have extra : side k m ≤ Fintype.card (Y i) := by simpa [w,i] using lower i (by simp [i])
    have pw : power m 1 = 3*2^m + power m 0 := by
      unfold power
      have : 0 < 2^m := by positivity
      omega
    rw [show (univ : Finset (Fin n)) = insert i (prefixSet n m) by
      ext l; simp [prefixSet,i,Fin.ext_iff]; omega,volume_insert (by simp [prefixSet,i]),pw,pow_add]
    exact Nat.mul_le_mul ((side_lower k m).trans extra) prev

#check construction
#print axioms construction
end SliceCore.Block.Joint.TwoList.AuxPencil.Stair
