module

public import RankEliminate
public import RankSchedule
public import RankAnalytic

@[expose] public section
noncomputable section
namespace PartitionRank.Release
open Classical Finset Chart GraphWitness

variable {k p b M h m : ℕ} {E X F : Type*} [Field F] [Fintype X] [Fintype F]
  {l r : E → Axis k} {D : Finset X} {s : Finset (Fin k)} {t : List (Fin k)} {T : Tensor k X F}

theorem iterate (o : X) (hp : 0 < p) (hm : 0 < M) {J : Type} [Fintype J] {S : System k J X F}
    (count : Fintype.card J ≤ b*p) (card : s.card = h) (focus : Focus S s)
    (nd : t.Nodup) (remaining : ∀ i, i ∈ s ↔ i ∉ t)
    (size : (needs k h b M).1 ≤ Fintype.card F) (input : (needs k h b M).2 * m ≤ p)
    (inv : Uniform l r S D s t T m) :
    ∃ (U : Tensor k X F) (L : Finset X) (a : ℕ) (u : List (Fin k)),
      Cost (T-U) a ∧ a + (k+1)*L.card ≤ charges k h b * p + (k+1)*D.card ∧
      u.Nodup ∧ u.toFinset = univ ∧ ∀ B, Admissible l r B → Free L B → Light B u U (p/M) := by
  induction h generalizing b m J s t D T with
  | zero =>
    have e := card_eq_zero.mp card
    subst s
    refine ⟨T,D,0,t,by rw [sub_self]; exact Cost.zero,by simp [charges],nd,?_,?_⟩
    · ext i; simpa using (remaining i).symm.not
    · intro B hb fr
      have lgt := inv B hb fr 0 (fun _ _ _ => rfl) S.zero
      rw [part_empty] at lgt
      exact lgt.mono ((Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact input))
  | succ h ih =>
    have nonempty : s.Nonempty := card_pos.mp (by omega)
    let i := s.max' nonempty
    have mem : i ∈ s := max'_mem _ _
    let u := s.erase i
    have eq : insert i u = s := insert_erase mem
    have hu : u.card = h := by unfold u; rw [card_erase_of_mem mem,card]; rfl
    have hk : u.card ≤ k := (card_le_univ u).trans_eq (Fintype.card_fin k)
    have last (j : J) (hj : i ∈ S.s j) : S.last j = i :=
      le_antisymm (le_max' _ _ (focus j (S.mem j))) (le_max' _ _ hj)
    obtain ⟨G⟩ := site S l r D i
    let b' := b * 2^k
    let N := (needs k h b' M).2
    have hn : 0 < N := needs_pos _ _ _ _ hm
    have fit : max (needs k h b' M).1 (points k b N) ≤ Fintype.card F := size
    let emb : Fin (points k b N) ↪ F :=
      (Fin.castLEEmb ((le_max_right _ _).trans fit)).trans (Fintype.equivFin F).symm.toEmbedding
    let Δ := univ.map emb
    have hd : Δ.card = points k b N := by simp [Δ]
    have budget : (G.p.n + (p / divisor k N + 1)) * u.card < Δ.card * (p / divisor k N + 1) := by
      rw [hd]; exact enough hk (G.le.trans count) hn
    have hf : Focus S (insert i u) := eq.symm ▸ focus
    obtain ⟨V,cost,light⟩ := eliminate o (notMem_erase i s) hf last G (eq.symm ▸ inv) Δ _ budget
    rw [hd] at light
    have ncount : Fintype.card (Site.Rest (S := S) (i := i)) ≤ b'*p :=
      Site.small.trans ((Nat.mul_le_mul_right _ count).trans_eq (by unfold b'; ring))
    have nrem (j) : j ∈ u ↔ j ∉ i::t := by simp [u,remaining]
    obtain ⟨U,L,a,v,huu,price,nodup,full,small⟩ := ih ncount hu (G.focus hf)
      (List.nodup_cons.mpr ⟨(remaining i).mp mem,nd⟩) nrem ((le_max_left _ _).trans fit)
      (amplify hk (show demand k b N * m ≤ p from input)) light
    refine ⟨U,L,(G.p.n+1)*2^u.card + a,v,?_,?_,nodup,full,small⟩
    · rw [← sub_add_sub_cancel T V U]; exact cost.add huu
    · have cj : G.p.n+1 ≤ (b+1)*p := by rw [add_mul,one_mul]; exact Nat.add_le_add (G.le.trans count) hp
      have c := Nat.mul_le_mul cj (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have dl := Nat.mul_le_mul_left (k+1) (G.price.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ count) _))
      have a1 := Nat.add_le_add_left dl (charges k h b' * p)
      apply le_trans _ (le_of_eq (show (b+1)*p*2^k + (charges k h b' * p +
        (k+1)*(D.card + (2*k+1)*(b*p))) = charges k (h+1) b*p + (k+1)*D.card by
        rw [charges]; unfold b'; ring))
      rw [add_assoc]; exact Nat.add_le_add c (price.trans a1)

end PartitionRank.Release
end
