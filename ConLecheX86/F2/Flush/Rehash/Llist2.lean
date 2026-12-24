import ConLecheX86.F2.Flush.Rehash.NotLevel2

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Prove.Cap16

namespace ConLecheX86.F2.Flush.Rehash

/-! ## A 64-bit load out of 32-bit cells -/

/-- The eight bytes of `hi ++ lo` are the four of `lo`, then the four of `hi`. -/
theorem unpack64_append32 (hi lo : BitVec 32) :
    unpack64 (hi ++ lo) = unpack32 lo ++ unpack32 hi := by
  simp only [unpack64, unpack32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext k hk
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    split <;> first | (exfalso; omega) | rfl | (congr 1; omega)

/-- **Two adjacent 32-bit cells are one 64-bit cell** (little-endian: the low half first). -/
theorem pts32_pair_eq (a : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) = (a ↦₆₄ (hi ++ lo)) := by
  rw [pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo64_eq_pointsToBytes,
    unpack64_append32, pointsToBytes_append]
  rfl

/-- **A 64-bit load at unit `j` of a list of 32-bit cells reads `u64At vs j`** (units `j` and `j + 1`). -/
theorem MemRd.of_words32_u64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hea : ea = a + BitVec.ofNat 64 (4 * j)) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At vs j) := by
  subst hea
  have hj : j < vs.length := by omega
  rw [WordList.words32_cell a vs j hj, List.drop_eq_getElem_cons hb, X86WP.Heap.pointsToWords32_cons,
    sepConj_left_comm (X86WP.Heap.pointsToWords32 a (vs.take j)), ← sepConj_assoc, pts32_pair_eq, sepConj_assoc] at h
  have hv : u64At vs j = vs[j + 1] ++ vs.getD j 0#32 := by
    unfold u64At
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [hv]
  exact MemRd.of_pts64 h

/-- The same at a scaled index with a displacement, `c(%a,%idx,4)` (`c % 4 = 0`). -/
theorem MemRd.of_words32_u64_ix {P F : SepProp} {a idx : BitVec 64} {vs : List (BitVec 32)} {c j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 c) .W64 (u64At vs j) :=
  MemRd.of_words32_u64 h (by rw [WordList.ix4_addr a idx c hc, hj]) hb

/-- **The arena units, whole, out of a cut's cells**. -/
theorem cutCells2_arena (x : Args2) (ra : Int64) (R : SepProp) (img : StoreImg2) (g : GenImg)
    (s : MachineData) :
    cutCells2 x ra R img g s ⊢ (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec img.us) ∗
      (((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 16 ∗
        (((s.regs.r14.toBitVec + 72#64) ↦₆₄ BitVec.ofNat 64 img.top) ∗
          ((s.regs.r14.toBitVec + 80#64) ↦₆₄ BitVec.ofNat 64 img.limit) ∗ ((s.regs.r14.toBitVec + 88#64) ↦₆₄ BitVec.ofNat 64 (img.limit - 3)) ∗
          HotCellsApp2 s.regs.r14.toBitVec img.tapp ∗
          HotCellsLam2 s.regs.r14.toBitVec img.tlam ∗
          HotCellsPi2 s.regs.r14.toBitVec img.tpi) ∗
        GenCells s.regs.r14.toBitVec g ∗ TierCells s.regs.r14.toBitVec x.P x.sb ∗ R) := by
  simp only [cutCells2, StoreCells2]
  xent

/-! ## The two lengths -/

/-- A level list's length word and size in units. The length is given as a NUMBER. -/
theorem llist_facts2 {us : List (BitVec 32)} {h : Nat} {v : Node} (h21 : tagOf v = 21)
    (hf : FieldsOK2 us h v) :
    ∃ n, u64At us (h + 2) = BitVec.ofNat 64 n ∧ v.units = 4 + 2 * ((n + 1) / 2) ∧ genVar v = true := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h21 <;> omega
  | l l => cases l <;> simp only [tagOf] at h21 <;> omega
  | ls hs =>
    simp only [FieldsOK2] at hf
    refine ⟨hs.length, hf.1, ?_, rfl⟩
    rw [units_not_small rfl]
    simp only [Node.words]
    omega
  | n n => cases n <;> simp only [tagOf] at h21 <;> omega
  | s y => simp only [tagOf] at h21; omega
  | bs y => simp only [tagOf] at h21; omega

/-- A string's length word and size in units. -/
theorem tstr_facts2 {us : List (BitVec 32)} {h : Nat} {v : Node} (h28 : tagOf v = 28)
    (hf : FieldsOK2 us h v) :
    ∃ n, u64At us (h + 2) = BitVec.ofNat 64 n ∧ v.units = 4 + 2 * ((n + 7) / 8) ∧ genVar v = true := by
  cases v with
  | e e => cases e <;> simp only [tagOf] at h28 <;> omega
  | l l => cases l <;> simp only [tagOf] at h28 <;> omega
  | ls hs => simp only [tagOf] at h28; omega
  | n n => cases n <;> simp only [tagOf] at h28 <;> omega
  | s y =>
    simp only [FieldsOK2] at hf
    refine ⟨y.utf8ByteSize, hf.1, ?_, rfl⟩
    rw [units_not_small rfl]
    simp only [Node.words]
    omega
  | bs y =>
    simp only [FieldsOK2] at hf
    refine ⟨y.size, hf.1, ?_, rfl⟩
    rw [units_not_small rfl]
    simp only [Node.words]
    omega

/-- `leaq 4(%rsi,%rsi)` after `(n + 1) >>> 1`, when nothing wraps. -/
theorem shr1_lea4 {n : Nat} (hn : n + 1 < 2 ^ 64) (_hs : 4 + 2 * ((n + 1) / 2) < 2 ^ 64) :
    ((BitVec.ofNat 64 n + 1#64) >>> 1 + (BitVec.ofNat 64 n + 1#64) >>> 1 + 4#64).toNat =
      4 + 2 * ((n + 1) / 2) := by
  have h1 : (BitVec.ofNat 64 n + 1#64).toNat = n + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    omega
  have h2 : ((BitVec.ofNat 64 n + 1#64) >>> 1).toNat = (n + 1) / 2 := by
    rw [BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, BitVec.toNat_add, h2, BitVec.toNat_ofNat]
  omega

/-- `leaq 4(%rsi,%rsi)` after `(n + 7) >>> 3`, when nothing wraps. -/
theorem shr3_lea4 {n : Nat} (hn : n + 7 < 2 ^ 64) (_hs : 4 + 2 * ((n + 7) / 8) < 2 ^ 64) :
    ((BitVec.ofNat 64 n + 7#64) >>> 3 + (BitVec.ofNat 64 n + 7#64) >>> 3 + 4#64).toNat =
      4 + 2 * ((n + 7) / 8) := by
  have h1 : (BitVec.ofNat 64 n + 7#64).toNat = n + 7 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    omega
  have h2 : ((BitVec.ofNat 64 n + 7#64) >>> 3).toNat = (n + 7) / 8 := by
    rw [BitVec.toNat_ushiftRight, h1, Nat.shiftRight_eq_div_pow]
  rw [BitVec.toNat_add, BitVec.toNat_add, h2, BitVec.toNat_ofNat]
  omega

variable [XHost]

omit [XHost] in
/-- A level list's hash has one chain. -/
theorem keyLong_tag21 {v : Node} (h21 : tagOf v = 21) : keyLong v = false := by
  cases v with
  | ls hs => rfl
  | e e => cases e <;> simp only [tagOf] at h21 <;> omega
  | l l => cases l <;> simp only [tagOf] at h21 <;> omega
  | n n => cases n <;> simp only [tagOf] at h21 <;> omega
  | s y => simp only [tagOf] at h21; omega
  | bs y => simp only [tagOf] at h21; omega

set_option maxHeartbeats 4000000 in
theorem r_llist2 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.llist img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, h21⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hfields : FieldsOK2 x.img.us h v := by
    have hfa := (hok.1.arena.node h entv hentv).2
    rw [hnodev] at hfa
    exact hfa
  obtain ⟨n, hw1, hunits, hvar⟩ := llist_facts2 h21 hfields
  have hoff : genOff v = 0 := genOff_zero_of_tag (Or.inl h21)
  have hspan : h + v.units ≤ x.P := by
    have ht := Tiles2.le (Tiles2.at_node htiles hlt hentv)
    rw [hnodev] at ht
    exact ht
  have hw1' : u64At img.us (h + 2) = u64At x.img.us (h + 2) :=
    u64At_congr (hinv.arena.high (h + 2) (by omega)) (hinv.arena.high (h + 3) (by omega))
  have hn : n + 1 < 2 ^ 64 := by omega
  have hrd : X86WP.MemRd (SepProp.Satisfies (cutCells2 x ra R img g s))
      (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64) .W64 (u64At img.us (h + 2)) :=
    MemRd.of_words32_u64_ix (c := 8) (cutCells2_arena x ra R img g s) (by rw [hrdi]) rfl (by omega)
  xrun hk
  xcut (Cut2.var img g h v.units h (h + v.units) v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinv, ⟨hv, letBehindB_tag (by omega)⟩, rfl, hlt,
      { rdx := ?_, rsi := ?_, isVar := hvar, ends := rfl, off := by omega, hiq := by omega,
        small := by omega }, ?_⟩
    · rw [hrdi]
    · rw [hw1', hw1, hunits]
      exact shr1_lea4 hn (by omega)
    · exact keyLong_tag21 h21
  · first
      | exact hm
      | (simp only [cutCells2, StoreCells2] at hm ⊢; xsep hm)
  · exact room_lt (by omega)

set_option maxHeartbeats 4000000 in
theorem r_tstr2 {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.tstr img g h v) := by
  xenter hk
  obtain ⟨hregs, hinv, hv, hlt, ⟨hnra, hnrc⟩, h28⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨hok, hcut, htiled, hz, hpsb, hpt, hsb64, hP2, hlimA, hlimL, hlimP, hlimG⟩ := hargs
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hwB' : RdOK s.regs.r15.toBitVec (4 * img.us.length) := by rw [hinv.arena.len]; exact hwB
  obtain ⟨entv, hentv, hnodev⟩ := node?_eq_some hv
  have hlen : img.us.length = x.st.cap := hinv.arena_ok.len
  have htop : x.st.top ≤ x.st.cap := hok.1.wf2.top_le
  have hcap : x.st.cap ≤ 2 ^ 32 := hok.1.wf2.cap_le
  have htopi : x.img.top = x.st.top := hok.1.top
  have hfields : FieldsOK2 x.img.us h v := by
    have hfa := (hok.1.arena.node h entv hentv).2
    rw [hnodev] at hfa
    exact hfa
  obtain ⟨n, hw1, hunits, hvar⟩ := tstr_facts2 h28 hfields
  have hoff : genOff v = 0 := genOff_zero_of_tag (Or.inr h28)
  have hspan : h + v.units ≤ x.P := by
    have ht := Tiles2.le (Tiles2.at_node htiles hlt hentv)
    rw [hnodev] at ht
    exact ht
  have hw1' : u64At img.us (h + 2) = u64At x.img.us (h + 2) :=
    u64At_congr (hinv.arena.high (h + 2) (by omega)) (hinv.arena.high (h + 3) (by omega))
  have hn : n + 7 < 2 ^ 64 := by omega
  have hrd : X86WP.MemRd (SepProp.Satisfies (cutCells2 x ra R img g s))
      (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 8#64) .W64 (u64At img.us (h + 2)) :=
    MemRd.of_words32_u64_ix (c := 8) (cutCells2_arena x ra R img g s) (by rw [hrdi]) rfl (by omega)
  xrun hk
  xcut (Cut2.vlen img g h v.units h (h + v.units) v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩,
      hinv, ⟨hv, letBehindB_tag (by omega)⟩, rfl, hlt,
      { rdx := ?_, rsi := ?_, isVar := hvar, ends := rfl, off := by omega, hiq := by omega,
        small := by omega }, fun us hu => by rw [hu] at h28; exact absurd (show (21 : Nat) = 28 from h28) (by decide)⟩
    · rw [hrdi]
    · rw [hw1', hw1, hunits]
      exact shr3_lea4 hn (by omega)
  · first
      | exact hm
      | (simp only [cutCells2, StoreCells2] at hm ⊢; xsep hm)
  · exact room_lt (by omega)

end ConLecheX86.F2.Flush.Rehash
