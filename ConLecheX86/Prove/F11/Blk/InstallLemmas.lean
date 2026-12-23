import ConLecheX86.Prove.F11.Blk.InstallForms
import ConLecheX86.Prove.Env.GateKeep

open Kraken.X64

open X86WP X86WP.Heap
open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.Env.Block

namespace ConLecheX86.Prove.F11.Blk.IPfx

/-! ## The view -/

theorem pushAll_fields : ∀ (cs : List CInfoH) (fe : EnvV),
    (EnvV.pushAll cs fe).base = fe.base ∧ (EnvV.pushAll cs fe).wk = fe.wk ∧
      (EnvV.pushAll cs fe).ovl = cs.reverse ++ fe.ovl
  | [], fe => ⟨rfl, rfl, rfl⟩
  | c :: cs, fe => by
    obtain ⟨h1, h2, h3⟩ := pushAll_fields cs (fe.push c)
    refine ⟨h1, h2, ?_⟩
    show (EnvV.pushAll cs (fe.push c)).ovl = _
    rw [h3]
    show cs.reverse ++ (c :: fe.ovl) = (c :: cs).reverse ++ fe.ovl
    simp

theorem pushAll_popOvlTo_zero (cs : List CInfoH) (E : EnvT) (wk : Wk) :
    (EnvV.pushAll cs (EnvV.ofT E wk)).popOvlTo 0 = EnvV.ofT E wk := by
  obtain ⟨h1, h2, -⟩ := pushAll_fields cs (EnvV.ofT E wk)
  unfold EnvV.popOvlTo
  rw [Nat.sub_zero, List.drop_length]
  generalize EnvV.pushAll cs (EnvV.ofT E wk) = V at h1 h2
  cases V
  cases h1; cases h2
  rfl

/-! ## Framing ENV's words above `et` -/

theorem fm_congr {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      fm_congr (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem kindOf_frame {ws ws' : List (BitVec 64)} {lim o : Nat} (ha : AgreeBelow ws ws' lim) (ho : o < lim) :
    kindOf ws' o = kindOf ws o := by
  unfold kindOf; rw [ha o ho]

theorem crecSize_frame {ws ws' : List (BitVec 64)} {lim o : Nat} (ha : AgreeBelow ws ws' lim) (ho : o < lim) :
    crecSize ws' o = crecSize ws o := by
  unfold crecSize; rw [ha o ho]

theorem c5Of_frame {ws ws' : List (BitVec 64)} {lim o : Nat} (ha : AgreeBelow ws ws' lim) (ho : o + 5 < lim) :
    c5Of ws' o = c5Of ws o := by
  unfold c5Of; rw [ha (o + 5) ho]

/-- The table test and table of a CREC below `lim`, framed. -/
theorem tabOf_frame {ws ws' : List (BitVec 64)} {lim o : Nat} (c : CInfoH) (ha : AgreeBelow ws ws' lim)
    (ho : o + 6 ≤ lim)
    (hin : kindOf ws o = 4 → c5Of ws o ≠ 0 → c5Of ws o + tableWords (fld (ws.getD (c5Of ws o) 0) 32 32) ≤ lim) :
    (if kindOf ws' o = 4 ∧ c5Of ws' o ≠ 0 then some (tableAt ws' (c5Of ws' o) c) else none) =
      (if kindOf ws o = 4 ∧ c5Of ws o ≠ 0 then some (tableAt ws (c5Of ws o) c) else none) := by
  rw [kindOf_frame ha (by omega), c5Of_frame ha (by omega)]
  by_cases hc : kindOf ws o = 4 ∧ c5Of ws o ≠ 0
  · rw [if_pos hc, if_pos hc, tableAt_frame c (hin hc.1 hc.2) ha]
  · rw [if_neg hc, if_neg hc]

theorem mapAt_ews (e : EnvImg) (ws : List (BitVec 64)) : ∀ j, mapAt { e with ews := ws } j = mapAt e j
  | 0 => rfl
  | j + 1 => by
    show (mapAt { e with ews := ws } j).set _ _ = _
    rw [mapAt_ews e ws j]
    rfl

/-! ## The chain -/

theorem chain_frame {ws ws' : List (BitVec 64)} {lim : Nat} (ha : AgreeBelow ws ws' lim) :
    ∀ (n o : Nat), (∀ p ∈ chainOffs ws o n, p < lim) →
      chainOffs ws' o n = chainOffs ws o n ∧ chainEnd ws' o n = chainEnd ws o n
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, o, h => by
    have ho : o < lim := h o (by rw [chainOffs_succ]; exact List.mem_cons_self)
    have hs : crecSize ws' o = crecSize ws o := crecSize_frame ha ho
    have ih := chain_frame ha n (o + crecSize ws o)
      (fun p hp => h p (by rw [chainOffs_succ]; exact List.mem_cons_of_mem _ hp))
    refine ⟨?_, ?_⟩
    · rw [chainOffs_succ, chainOffs_succ, hs, ih.1]
    · show chainEnd ws' (o + crecSize ws' o) n = chainEnd ws (o + crecSize ws o) n
      rw [hs, ih.2]

theorem chainOffs_snoc (ws : List (BitVec 64)) :
    ∀ (n o : Nat), chainOffs ws o (n + 1) = chainOffs ws o n ++ [chainEnd ws o n]
  | 0, _ => rfl
  | n + 1, o => by
    rw [chainOffs_succ, chainOffs_snoc ws n (o + crecSize ws o), chainOffs_succ]
    rfl

theorem chainEnd_snoc (ws : List (BitVec 64)) :
    ∀ (n o : Nat), chainEnd ws o (n + 1) = chainEnd ws o n + crecSize ws (chainEnd ws o n)
  | 0, _ => rfl
  | n + 1, o => chainEnd_snoc ws n (o + crecSize ws o)

/-- The chain of a `BlockAt` lies below its `et`. -/
theorem blockAt_offs_lt {ws : List (BitVec 64)} {et j0 : Nat} {L : List CInfoH} (hB : BlockAt ws et j0 L) :
    ∀ p ∈ chainOffs ws j0 L.length, p + 6 ≤ et := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hil : i < L.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    rwa [chainOffs_length] at this
  exact (hB.crec i L[i] p (List.getElem?_eq_getElem hil) hi).1

/-- The chain of `n` records from `o` ends at or past `o`. -/
theorem le_chainEnd (ws : List (BitVec 64)) : ∀ (n o : Nat), o ≤ chainEnd ws o n
  | 0, _ => Nat.le_refl _
  | n + 1, o => Nat.le_trans (Nat.le_add_right _ _) (le_chainEnd ws n (o + crecSize ws o))

/-- **A record of the chain ends at or below the chain's end**: the offsets are the partial sums of the size
words, so record `i`'s tile ends at record `i + 1`'s offset, at or below `chainEnd`. (`blockAt_offs_lt` bounds
where a record STARTS; the laid-out frames need where it ENDS.) -/
theorem chain_tile_le (ws : List (BitVec 64)) (j0 n : Nat) :
    ∀ (i o : Nat), i < n → (chainOffs ws j0 n)[i]? = some o → o + crecSize ws o ≤ chainEnd ws j0 n := by
  induction n generalizing j0 with
  | zero => intro i o hi _; omega
  | succ n ih =>
    intro i o hi ho
    rw [chainOffs_succ] at ho
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
      cases ho
      exact le_chainEnd ws n _
    | succ i =>
      simp only [List.getElem?_cons_succ] at ho
      exact ih (j0 := j0 + crecSize ws j0) i o (by omega) ho

theorem blockAt_tile_le {ws : List (BitVec 64)} {et j0 : Nat} {L : List CInfoH} (hB : BlockAt ws et j0 L)
    {i o : Nat} (hi : i < L.length) (ho : (chainOffs ws j0 L.length)[i]? = some o) :
    o + crecSize ws o ≤ et := by
  have h := chain_tile_le ws j0 L.length i o hi ho
  rw [hB.last] at h
  exact h

theorem blockAt_laid_step {e : EnvImg} {j0 : Nat} {L : List CInfoH} {c : CInfoH} {ws' : List (BitVec 64)}
    (hB : BlockAt e.ews e.et j0 L) (ha : AgreeBelow e.ews ws' e.et)
    (hoffs : chainOffs ws' j0 (L.length + 1) = chainOffs e.ews j0 L.length ++ [e.et])
    (hnew : Laid.LaidOut ws' e.et c) :
    ∀ (i : Nat) (c' : CInfoH) (o : Nat), (L ++ [c])[i]? = some c' →
      (chainOffs ws' j0 (L ++ [c]).length)[i]? = some o → Laid.LaidOut ws' o c' := by
  have hlen : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  intro i c' o hc' ho
  rw [List.length_append, List.length_singleton, hoffs] at ho
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hc'
    rw [List.getElem?_append_left (by rw [hlen]; exact hi)] at ho
    have h1 : 1 ≤ e.et := by have := (hB.crec i c' o hc' ho).1; omega
    exact (hB.laid i c' o hc' ho).frame (hB.crec i c' o hc' ho)
      (Laid.tileAgree_of_below (blockAt_tile_le hB hi ho) (hB.laid i c' o hc' ho).1.1 h1 ha)
  · rw [List.getElem?_append_right (by omega)] at hc'
    rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at ho
    have hi' : i - L.length = 0 := by
      rcases Nat.eq_zero_or_pos (i - L.length) with h0 | h0
      · exact h0
      · rw [List.getElem?_eq_none (by simp; omega)] at hc'; cases hc'
    rw [hi'] at hc' ho
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc' ho
    subst hc'
    subst ho
    exact hnew

theorem blockAt_thm0_step {e : EnvImg} {j0 : Nat} {L : List CInfoH} {c : CInfoH} {ws' : List (BitVec 64)}
    (hB : BlockAt e.ews e.et j0 L) (ha : AgreeBelow e.ews ws' e.et)
    (hoffs : chainOffs ws' j0 (L.length + 1) = chainOffs e.ews j0 L.length ++ [e.et])
    (hknew : kindOf ws' e.et ≠ 3) :
    ∀ (i o : Nat), (chainOffs ws' j0 (L ++ [c]).length)[i]? = some o → kindOf ws' o = 3 →
      ConLecheX86.Prove.Env.u32At ws' (o + 2) 1 = 0 := by
  have hlen : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  intro i o ho hk
  rw [List.length_append, List.length_singleton, hoffs] at ho
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left (by rw [hlen]; exact hi)] at ho
    have hb : o + 6 ≤ e.et :=
      (hB.crec i (L[i]'hi) o (List.getElem?_eq_getElem hi) ho).1
    have hk' : kindOf e.ews o = 3 := by
      unfold kindOf at hk ⊢; rw [← ha o (by omega)]; exact hk
    have hz := hB.thm0 i o ho hk'
    have hw2 : ws'.getD (o + 2 + 1 / 2) 0 = e.ews.getD (o + 2 + 1 / 2) 0 := ha _ (by omega)
    show ConLecheX86.Prove.Env.u32At ws' (o + 2) 1 = 0
    unfold ConLecheX86.Prove.Env.u32At at hz ⊢
    rw [hw2]; exact hz
  · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at ho
    have hi' : i - L.length = 0 := by
      rcases Nat.eq_zero_or_pos (i - L.length) with h0 | h0
      · exact h0
      · rw [List.getElem?_eq_none (by simp; omega)] at ho; cases ho
    rw [hi'] at ho
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
    subst ho
    exact absurd hk hknew

/-- **One area-1 make extends the block**: the CREC of `c` at `et`. -/
theorem blockAt_step {e : EnvImg} {j0 sz : Nat} {L : List CInfoH} {c : CInfoH} {tb : Option ProjTableH}
    {ws' : List (BitVec 64)} {fv : RecRuleFireH} (hB : BlockAt e.ews e.et j0 L)
    (hm : CrecMadeE e ws' sz c tb fv) :
    BlockAt ws' (e.et + sz) j0 (L ++ [c]) ∧
      chainOffs ws' j0 (L.length + 1) = chainOffs e.ews j0 L.length ++ [e.et] := by
  obtain ⟨_, _, ha, _, hsz, hcr, htb, hL⟩ := hm
  have hlt : ∀ p ∈ chainOffs e.ews j0 L.length, p < e.et := fun p hp => by have := blockAt_offs_lt hB p hp; omega
  obtain ⟨hfo, hfe⟩ := chain_frame ha L.length j0 hlt
  have hlast := hB.last
  have hoffs : chainOffs ws' j0 (L.length + 1) = chainOffs e.ews j0 L.length ++ [e.et] := by
    rw [chainOffs_snoc, hfo, hfe, hlast]
  have hlen : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  refine ⟨⟨?_, ?_, ?_, blockAt_laid_step hB ha hoffs hL.1, blockAt_thm0_step hB ha hoffs hL.2.1⟩, hoffs⟩
  · intro i c' o hc' ho
    rw [List.length_append, List.length_singleton, hoffs] at ho
    by_cases hi : i < L.length
    · rw [List.getElem?_append_left hi] at hc'
      rw [List.getElem?_append_left (by rw [hlen]; exact hi)] at ho
      exact ((hB.crec i c' o hc' ho).frame ha).mono (by omega)
    · rw [List.getElem?_append_right (by omega)] at hc'
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at ho
      have hi' : i - L.length = 0 := by
        rcases Nat.eq_zero_or_pos (i - L.length) with h0 | h0
        · exact h0
        · rw [List.getElem?_eq_none (by simp; omega)] at hc'; cases hc'
      rw [hi'] at hc' ho
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc' ho
      subst hc' ho
      exact hcr
  · intro i o ho h4 h5
    rw [List.length_append, List.length_singleton, hoffs] at ho
    by_cases hi : i < L.length
    · rw [List.getElem?_append_left (by rw [hlen]; exact hi)] at ho
      have hb : o + 6 ≤ e.et := blockAt_offs_lt hB o (List.mem_of_getElem? ho)
      rw [kindOf_frame ha (by omega)] at h4
      rw [c5Of_frame ha (by omega)] at h5 ⊢
      have hin := hB.tables_in i o ho h4 h5
      have hlt5 : c5Of e.ews o < e.et := by unfold tableWords at hin; omega
      rw [ha _ hlt5]
      omega
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at ho
      have hi' : i - L.length = 0 := by
        rcases Nat.eq_zero_or_pos (i - L.length) with h0 | h0
        · exact h0
        · rw [List.getElem?_eq_none (by simp; omega)] at ho; cases ho
      rw [hi'] at ho
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      cases tb with
      | none => exact absurd htb h5
      | some t =>
        obtain ⟨_, _, hin, hnf, _⟩ := htb
        have hnf' : fld (ws'.getD (c5Of ws' e.et) 0) 32 32 = t.numFields := hnf
        rw [hnf']; exact hin
  · rw [List.length_append, List.length_singleton, chainEnd_snoc, hfe, hlast, hsz]

/-- `blockTabs` reads only the words of its CRECs and tables. -/
theorem blockTabs_step {e : EnvImg} {j0 sz : Nat} {L : List CInfoH} {c : CInfoH} {tb : Option ProjTableH}
    {ws' : List (BitVec 64)} {fv : RecRuleFireH} (hB : BlockAt e.ews e.et j0 L)
    (hm : CrecMadeE e ws' sz c tb fv) :
    blockTabs ws' (chainOffs ws' j0 (L ++ [c]).length) (L ++ [c]) =
      blockTabs e.ews (chainOffs e.ews j0 L.length) L ++ tb.toList := by
  have hoffs := (blockAt_step hB hm).2
  obtain ⟨_, _, ha, _, _, hcr, htb, -⟩ := hm
  have hlen : (chainOffs e.ews j0 L.length).length = L.length := chainOffs_length _ _ _
  rw [List.length_append, List.length_singleton, hoffs]
  unfold blockTabs
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  congr 1
  · apply fm_congr
    intro i hi
    rw [List.mem_range] at hi
    rw [List.getElem?_append_left hi, List.getElem?_append_left (by rw [hlen]; exact hi)]
    cases hc : L[i]? with
    | none => rfl
    | some c' =>
      cases ho : (chainOffs e.ews j0 L.length)[i]? with
      | none => rfl
      | some o =>
        dsimp only
        have hb : o + 6 ≤ e.et := blockAt_offs_lt hB o (List.mem_of_getElem? ho)
        exact tabOf_frame c' ha hb (fun h4 h5 => hB.tables_in i o ho h4 h5)
  · rw [List.filterMap_cons, List.filterMap_nil]
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_append_right (by rw [hlen]; exact Nat.le_refl _), hlen, Nat.sub_self]
    simp only [List.getElem?_cons_zero]
    cases tb with
    | none =>
      have h5 : ¬ (kindOf ws' e.et = 4 ∧ c5Of ws' e.et ≠ 0) := fun h => h.2 htb
      rw [if_neg h5]; rfl
    | some t =>
      obtain ⟨h4, hlt, _, _, htab⟩ := htb
      have h5 : kindOf ws' e.et = 4 ∧ c5Of ws' e.et ≠ 0 := ⟨h4, by omega⟩
      rw [if_pos h5, htab]; rfl

/-- **The block's records hand out `Laid.FireDead`**, at any words that agree below `et` and any later store:
the self-framing shape of `GrowsW`'s sixteenth conjunct, so the install's post hands it on without a frame of
its own. -/
def BlockFire (ews : List (BitVec 64)) (et j0 n : Nat) (st : Store) : Prop :=
  ∀ (i o : Nat), (chainOffs ews j0 n)[i]? = some o →
    ∀ (ws : List (BitVec 64)) (st' : Store), (∀ j, j < et → ws.getD j 0 = ews.getD j 0) →
      st.top ≤ st'.top → (∀ x, (st.node? x).isSome → (st'.node? x).isSome) →
      Laid.FireDead ws st' o

/-- The empty block hands out nothing. -/
theorem blockFire_nil {ews : List (BitVec 64)} {et j0 : Nat} {st : Store} : BlockFire ews et j0 0 st :=
  fun _ _ ho => by simp [chainOffs] at ho

end ConLecheX86.Prove.F11.Blk.IPfx
