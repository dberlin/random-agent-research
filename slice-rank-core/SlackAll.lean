module

public import SlackCertificate
public import SlackRecover
public import SlackSelect

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Finset Joint JointKernel SlackInterior Module

variable {m n N q e : ℕ} {K X Y : Type} [Field K]

private theorem stack_base (B : Subfield K) {P : Scan N K X} {Q : Scan N K Y}
    (bp : ∀ v, (∀ k, v k ∈ B) → ∀ i, P v i ∈ B)
    (bq : ∀ v, (∀ k, v k ∈ B) → ∀ i, Q v i ∈ B) :
    ∀ v, (∀ k, v k ∈ B) → ∀ i, stack P Q v i ∈ B := by
  rintro v h (i|i)
  · exact bp v h i
  · exact bq v h i

private theorem init_base (B : Subfield K) (x : Parameters n N → K) (base : ∀ p, x p ∈ B)
    (l : ℕ) (h : l ≤ N) (p : Fin n) :
    ∀ v, (∀ k, v k ∈ B) → ∀ i, initScan l h x p v i ∈ B := by
  intro v hv i
  change (∑ k, x (p,Fin.castLE h i,k) * v k) ∈ B
  exact B.sum_mem fun k _ => B.mul_mem (base _) (hv k)

/-- The tests are selected on the simultaneous family, not on a
particular representation of a tensor in a generator space. -/
theorem all_meters (hn : 3 ≤ n) (hnm : n = m+2) (hq : 0 < q) : AllMeters n m q e hnm := by
  intro N _ lown wide K _ _ B _ J _ t G size two allowed prices R L U br off pure x base a σ slot
  let p := a (.inl false)
  let r := a (.inl true)
  have ne : p ≠ r := fun h => by cases a.injective h
  let w := width q (n^n)
  have wl : w 1 ≤ N := wide ⟨1,by omega⟩
  have tall (i : Fin m) : w (i.val+2) ≤ N := wide ⟨i.val+2,by omega⟩
  let A := initScan _ wl x p
  let D := initScan _ wl x r
  let W (j : J) := pairSpan (G j) p r
  let left (j : J) := p ∈ allowed j
  let right (j : J) := r ∈ allowed j
  obtain ⟨P,Q,bp,bq,det⟩ := choose_low (e := e) (n := n) B W left right
    (fun j => (prices j p r ne).1) (fun j => (prices j p r ne).2.1)
    (fun j => (prices j p r ne).2.2) A D
  let M := stack P A
  let V := stack Q D
  let S (i : Fin m) := axisMap x (a (.inr i))
  let Z (i : Fin m) := initScan _ (tall i) x (a (.inr i))
  obtain ⟨R0,R1,R2,b0,b1,b2,select⟩ := select_readings (e := e) a σ slot hn hnm hq B lown tall
    G size two M V S left right det
  let raw := readout a (stack M R) (stack V R) (fun i => stack (Z i) R)
  refine ⟨(meter R0 R1 R2).comp raw,?_,?_⟩
  · intro T bt d
    apply meter_base B R0 R1 R2 b0 b1 b2 (raw T) _ d
    exact readout_base a B _ _ _ (stack_base B (stack_base B bp (init_base B x base _ wl p)) br)
      (stack_base B (stack_base B bq (init_base B x base _ wl r)) br)
      (fun i => stack_base B (init_base B x base _ (tall i) _) br) T bt
  intro j direction T mem zero
  obtain ⟨edge,none,cols,rows,high⟩ := meter_zero R0 R1 R2 (raw T) zero
  let F := readout a M V Z (U j T)
  let H := fun u v (z : ∀ i : Fin m, Hi q n i) => raw T u v (plain z)
  let E := restore M (L j p)
  let C := restore V (L j r)
  have decode (h : ∀ i : Fin m, Hi q n i) :
      (fun u v => F u v h) = compressPair E C (fun u v => H u v h) := by
    refine (decode_scan a R M V Z (L j) (U j) (pure j) T ?_ h).trans ?_
    · rintro u v z ⟨i,k,hk⟩
      exact edge u v ⟨z,i,Or.inl ⟨k,hk⟩⟩
    · exact congrArg (compressPair E C) (funext fun u => funext fun v =>
        (plain_read a R (stack M R) (stack V R) Z T u v h).symm)
  have data := select j (U j T) mem
  dsimp only at data
  have reading (u v) (h : ∀ i : Fin m, Hi q n i) :
      readout a M V (Z := fun _ => Fin N) S (U j T) u v (fun i => Fin.castLE (tall i) (h i)) = F u v h :=
    scan_restrict a M V S (fun i => Fin.castLE (tall i)) (U j T) u v h
  simp_rw [reading] at data
  have fibre (h : ∀ i : Fin m, Hi q n i) :
      (fun u v => F u v h) ∈ (W j).map (compressPair M V) := by
    by_cases hr : right j
    · exact data.2.2 (direction hr) hr (recover_both E C R2 H F decode high) h
    have ce : C = firstBlock := by unfold C; rw [off j r hr,restore_zero]
    have dc := decode
    rw [ce] at dc
    by_cases hp : left j
    · obtain ⟨col,row⟩ := recover_one E R1 (initialBlock _ q (Widths.columns q e)) H F dc cols rows
      rw [data.2.1 hp hr col row h]
      exact zero_mem _
    have ee : E = firstBlock := by unfold E; rw [off j p hp,restore_zero]
    rw [ee] at dc
    have id : (fun b : LowSlot q n × LowSlot q n × (∀ i : Fin m, Hi q n i) =>
        F b.1 b.2.1 b.2.2) = fun b => H (.inl b.1) (.inl b.2.1) b.2.2 :=
      funext fun b => congrFun (congrFun (dc b.2.2) b.1) b.2.1
    rw [data.1 hp hr (by rw [id]; exact none) h]
    exact zero_mem _
  constructor
  · rintro h ⟨i,small⟩ u v
    have vanish : (fun u v => H u v h) = 0 := funext fun u => funext fun v =>
      edge u v ⟨plain h,i,Or.inr ⟨h i,rfl,small⟩⟩
    have eq := decode h
    rw [vanish,map_zero] at eq
    exact (stacked_read a A D Z P Q (U j T) u v h).symm.trans
      (congrFun (congrFun eq (.inr u)) (.inr v))
  · intro h
    obtain ⟨Y,hY,eq⟩ := fibre h
    refine ⟨Y,hY,?_⟩
    funext u v
    exact (congrFun (congrFun eq (.inr u)) (.inr v)).trans (stacked_read a A D Z P Q (U j T) u v h)

#check all_meters
#print axioms all_meters
end SliceCore.Block.Rectangular.Slack
