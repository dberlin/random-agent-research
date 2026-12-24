module

public import Transfer
public import Digits

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset Components RankScale

variable {I M : Type} [DecidableEq I] [Fintype I] [Monoid M]
  {owner : ℕ → I} {active : Finset ℕ} {u : ℕ → Bool → M}
  {N R J L t e n : ℕ}

private theorem join {x y : I → Bool} {H : ℕ} (hp : 0 < H) (dvd : H ∣ N)
    (eq : ∀ h : Fin (N/H), interval owner active u x (h.val*H) H =
      interval owner active u y (h.val*H) H)
    (a d : ℕ) (ha : H ∣ a) (hd : H ∣ d) (endpt : a+d ≤ N) :
    interval owner active u x a d = interval owner active u y a d := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_comm H k] at endpt ⊢
  induction k with
  | zero => simp [interval,piece]
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at endpt
    have h : H ∣ a+k*H := dvd_add ha (dvd_mul_left _ _)
    have idx : (a+k*H)/H < N/H := by
      by_contra! bad
      have low := Nat.mul_le_mul_right H bad
      rw [Nat.div_mul_cancel dvd,Nat.div_mul_cancel h] at low
      omega
    have last := eq ⟨_,idx⟩
    simp only [Nat.div_mul_cancel h] at last
    rw [Nat.succ_mul,interval_add,interval_add owner active u y,ih (by omega),last]

variable [Fintype M] [DecidableEq M]

/-- One scale and one chart decode all aligned intervals, without conditioning
any assignment or testing ranks at a different site for repeated occurrences. -/
theorem scale_chart (u : ℕ → Bool → M) (law : ∀ z : M, z^(n+e) = z^n)
    (ht : 0 < t) (hl : 0 < L) (scales : J = 64 * Fintype.card M * t)
    (hr : 32*t ≤ R) (base : 144*L*Fintype.card M*t^2*Fintype.card M^t ≤ R)
    (dvd : R^J ∣ N) (pad : N ≤ 2*t*Fintype.card I) (bounded : active ⊆ range N)
    (light : ∀ i, (active.filter fun p => owner p = i).card ≤ t) :
    ∃ j < J, ∃ (x : I → Bool) (U : Finset I) (Q : Finset (ℕ × Finset I)),
      (∃ b, ∀ i ∈ U, x i = b) ∧ Fintype.card I ≤ 48*t*R^j*Fintype.card M^t*U.card ∧
      L*Q.card ≤ U.card ∧ Q.card * R^(j+1) ≤ N * Fintype.card M ∧
      (∀ q ∈ Q, 0 < q.1 ∧ q.1 ∣ e ∧ q.2 ⊆ U) ∧
      ∀ B ⊆ U, ∀ C ⊆ U, (∀ q ∈ Q, reading q B = reading q C) →
        ∀ a d, R^J ∣ a → R^J ∣ d → a+d ≤ N →
          interval owner active u (toggle x B) a d = interval owner active u (toggle x C) a d := by
  have pos : 0 < R := by omega
  have jp : 0 < J := by rw [scales]; positivity
  have divides (j : ℕ) (hj : j < J) : R*R^j ∣ R^J := by
    rw [← pow_succ']; exact Nat.pow_dvd_pow _ hj
  have all (j : ℕ) := digits (pow_pos pos (min j (J-1))) pos
    ((divides _ (by omega : min j (J-1) < J)).trans dvd)
  choose digit l r move using all
  let A := univ.filter fun p : Fin N => p.val ∈ active
  let loc := reads A (owner ∘ Fin.val) Fin.val
  have positions (i z) : z ∈ loc i ↔ z ∈ active ∧ owner z = i := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
    · rintro ⟨hz,own⟩
      exact mem_image.mpr ⟨⟨z,mem_range.mp (bounded hz)⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,own⟩,rfl⟩
  have cap (i) : (loc i).card ≤ t := by
    apply le_trans _ (light i)
    exact card_le_card fun z hz => mem_filter.mpr ((positions i z).mp hz)
  have cost (i) : (A.filter fun p => owner p.val = i).card ≤ t := by
    simpa only [loc,reads,card_image_of_injective _ Fin.val_injective,Function.comp_apply] using cap i
  obtain ⟨j,hj,x,S,sz,sep,good⟩ := separated
    (nesting (N := N) owner active u J pos) scales ht hr owner Fin.val digit
    ⟨0,pos⟩ ⟨R-1,by omega⟩ l r A cost (by simpa using pad)
  have moves := move j
  rw [min_eq_left (by omega : j ≤ J-1)] at moves
  have pass := transfer pos bounded positions (digit j) (l j) (r j) moves good
  let H := R*R^j
  have hp : 0 < H := Nat.mul_pos pos (pow_pos pos j)
  have dh : H ∣ N := (divides j hj).trans dvd
  let P := Fin (N/H)
  let a : P → ℕ := fun p => p.val*H
  have packed : Fintype.card P*H = N := by rw [Fintype.card_fin,Nat.div_mul_cancel dh]
  have dis (p q : P) (z) (pz : a p ≤ z) (zp : z < a p+H) (qz : a q ≤ z) (zq : z < a q+H) : p = q := by
    apply Fin.ext
    exact (Nat.div_eq_of_lt_le pz (by rwa [Nat.succ_mul])).symm.trans
      (Nat.div_eq_of_lt_le qz (by rwa [Nat.succ_mul]))
  rw [pow_succ'] at sep
  obtain ⟨U,Q,_,flat,size,bill,num,ord,dec⟩ := priced (a := a) (active := (· ∈ active))
    (rebase owner active u x) x law ht (pow_pos pos j) hl base (packed.le.trans pad) sz
    positions dis cap sep (fun p => (pass p.val).1) (fun p => (pass p.val).2)
  refine ⟨j,hj,x,U,Q,flat,size,bill,?_,ord,?_⟩
  · rw [pow_succ']
    exact (Nat.mul_le_mul_right H num).trans_eq ((Nat.mul_right_comm _ _ _).trans
      (congrArg (· * Fintype.card M) packed))
  intro B hb C hc same b d db dd bd
  refine join hp dh ?_ b d ((divides j hj).trans db) ((divides j hj).trans dd) bd
  intro p
  have one := dec B hb C hc same [p]
  simp only [List.map_singleton,List.prod_singleton,piece,rebased] at one
  exact one

#print axioms scale_chart
end MonoidRestrictions.Physical
