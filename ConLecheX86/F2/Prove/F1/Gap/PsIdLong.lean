import ConLecheX86.F2.Prove.F1.Gap.PsIdNone

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model.Renum
open ConLecheX86.Prove.F1 (LineArgs LineInv line bytesU rd_at byte32_toNat off_toNat)
open ConLecheX86.Prove.F1.Swar (IsD val)
open ConLecheX86.Prove.F1.Apply (IdImg IdCells)
open ConLecheX86.F2.Prove.F1.FarDigits (valFrom)
open ConLecheX86.Hand.Prove.F1.Far (FarImg FarCells slots slots_getD slot_split slot_index slot_addr)
open ConLecheX86.Hand.Prove.F1.PsId (code Digits)

namespace ConLecheX86.F2.Prove.F1.Gap.PsId

variable [XHost]

omit [XHost] in
/-- One step of the digits' hash. -/
theorem hash_step {L : List (BitVec 8)} {i a : Nat} (hi : i < L.length) :
    (L.take (i + 1)).foldl (fun h b => (h * 1821285621 + b.toNat) % 2 ^ 64) a = ((L.take i).foldl (fun h b => (h * 1821285621 + b.toNat) % 2 ^ 64) a * 1821285621 + L[i].toNat) % 2 ^ 64 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The home of a long key, over the hash of its digits. -/
theorem home_long {y : IdA} {n : Nat} (hn : 19 < n) (hdig : Digits y.a n) (hval : numOf y.a.L = val y.a.L n) {r : BitVec 64}
    (hr : r.toNat = (y.a.L.take n).foldl (fun h b => (h * 1821285621 + b.toNat) % 2 ^ 64) (y.κ + 4 + 8 * n)) :
    ((r * 11400714819323198485#64) >>> 32).toNat = hm (y.κ, numOf y.a.L) := by
  obtain ⟨hc, -⟩ := canon_take hdig (by lia)
  have hbig := long_big hdig hn
  have hl : (y.a.L.take n).length = n := by rw [List.length_take]; have := hdig.1; lia
  have hd : digs (numOf y.a.L) = y.a.L.take n := by rw [hval]; exact digs_eq hc
  unfold hm
  rw [ite_eq_right (by dsimp only; lia)]
  show _ = homeD y.κ (digs (numOf y.a.L))
  rw [hd]
  unfold homeD farMul
  rw [hl, BitVec.toNat_ushiftRight, BitVec.toNat_mul, hr, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

set_option maxHeartbeats 2000000 in
theorem r_hash {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (F : FarImg) (fs : Fars) (i : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.hash n F fs i) := by
  xenter hk
  obtain ⟨⟨B, hsp, hC⟩, ⟨hn19, hdig, hval⟩, ⟨e8, e9, e7⟩, hfar, hi, h11, h10⟩ := hpre
  have hn := hdig.1
  have hL := B.args.2.1.2
  have hrd := rd_at (Q := M2 y R ra t true F) (a := y.a.p) (L := y.a.L) (addr := s.regs.r11.toBitVec) i .W8 (by simp only [M2, Core]; xent) (by simp only [Width.bytes]; lia) h11
  have hro : RdOK s.regs.r11.toBitVec 1 := RdOK.within B.acc.1 (by rw [h11, off_toNat (by lia)]; lia)
  have hnext : ∀ b : BitVec 64, b.toNat = (y.a.L[i]'(by lia)).toNat → (s.regs.r10.toBitVec * 1821285621#64 + b).toNat =
      (y.a.L.take (i + 1)).foldl (fun h b => (h * 1821285621 + b.toNat) % 2 ^ 64) (y.κ + 4 + 8 * n) := by
    intro b hb
    rw [hash_step (by lia), ← h10, BitVec.toNat_add, BitVec.toNat_mul, hb, BitVec.toNat_ofNat]
    lia
  have hbyte : (BitVec.setWidth 64 (BitVec.setWidth 32 (wordOfBytes .W8 ((y.a.L.drop i).take 1)))).toNat = (y.a.L[i]'(by lia)).toNat := by
    rw [BitVec.toNat_setWidth, byte32_toNat (by lia)]
    have := (y.a.L[i]'(by lia)).isLt; lia
  have h11' : s.regs.r11.toBitVec + 1#64 = y.a.p + BitVec.ofNat 64 (i + 1) := by
    rw [h11, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  have hend : (s.regs.r11.toBitVec + 1#64 = s.regs.rdx.toBitVec) ↔ i + 1 = n := by
    rw [h11', B.rdx]
    constructor
    · intro h
      have := congrArg (fun a => (a - y.a.p).toNat) h
      simp only [off_toNat (p := y.a.p) (show i + 1 < 2 ^ 64 by lia), off_toNat (p := y.a.p) (show n < 2 ^ 64 by lia)] at this
      exact this
    · intro h; rw [h]
  xrun hk
  ·
    rename_i hne
    have hin : i + 1 ≠ n := fun e => ne_of_beq_false hne (hend.mpr e)
    xcut (.hash n F fs (i + 1))
    · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hn19, hdig, hval⟩, ⟨e8, e9, e7⟩, hfar, by lia, h11', ?_⟩
      rw [BitVec.add_comm]; exact hnext _ hbyte
    · exact hm
    · show 2 ^ 59 + (n - (i + 1)) < 2 ^ 59 + (n - i); lia
  ·
    rename_i he _ _ _ _ _ _
    have hin := hend.mp he
    have hh := hnext _ hbyte
    rw [hin] at hh
    have hhome := home_long hn19 hdig hval hh
    xcut (.llook n F fs 0)
    · refine ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hn19, hdig, hval⟩, ⟨e8, e9, e7⟩, hfar, .zero, ?_⟩
      unfold slotOf slotAt
      rw [Nat.add_zero, ← hhome, BitVec.add_comm (BitVec.setWidth 64 _)]
    · exact hm
    · show 2 ^ 40 + (F.ws.length - 0) * (n + 2) < 2 ^ 59 + (n - i)
      obtain ⟨e, hT⟩ := hC.tab 0
      have he : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hT.le
      have hlen := hT.len
      have hn29 : n + 2 ≤ 2 ^ 29 + 1 := by
        have : y.κ + 4 + 8 * n < 2 ^ 32 := e7
        lia
      have hm := Nat.mul_le_mul (show F.ws.length - 0 ≤ 2 ^ 29 by lia) hn29
      lia

/-! ## The digits of an entry -/

omit [XHost] in
/-- The piece that has the bytes. -/
theorem readAt_piece : ∀ {cs : Chunks} {a : BitVec 64} {n : Nat} {ds : List (BitVec 8)}, readAt cs a n = some ds →
    ∃ c ∈ cs, (a - c.1).toNat + n ≤ c.2.length ∧ ds = (c.2.drop (a - c.1).toNat).take n ∧ ∃ G, chunkCells cs = (c.1 ↦ᵣ c.2) ∗ G
  | [], _, _, _, h => by cases h
  | c :: r, a, n, ds, h => by
    unfold readAt at h
    split at h
    · rename_i hc; cases h
      exact ⟨c, List.mem_cons_self, hc, rfl, chunkCells r, rfl⟩
    · obtain ⟨c', hm, h1, h2, G, h3⟩ := readAt_piece h
      exact ⟨c', List.mem_cons_of_mem _ hm, h1, h2, (c.1 ↦ᵣ c.2) ∗ G, by unfold chunkCells; rw [h3]; ac_rfl⟩

set_option maxHeartbeats 2000000 in
theorem r_llook {k : Nat} (hk : XInfixAt code k) (y : IdA) (R : SepProp) (ra : Int64) (t : MachineData) (n : Nat) (F : FarImg) (fs : Fars) (d : Nat) :
    (cuts y R ra t).Region (psIdC.Outcome 40 y R ra t) (.llook n F fs d) := by
  xenter hk
  obtain ⟨⟨B, hsp, hC⟩, ⟨hn19, hdig, hval⟩, ⟨e8, e9, e7⟩, hfar, hway, h10⟩ := hpre
  obtain ⟨hstk, -, hS, h14⟩ := accs B
  obtain ⟨hκ, -⟩ := kind_cases B.args
  have hdi : s.regs.rdi.toBitVec = y.a.p := by rw [B.rdi]; exact B.args.1
  have hok := hC.ok
  obtain ⟨e, hT⟩ := hC.tab d
  have he : 2 ^ e ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hT.le
  have hrS := RdOK.of_wr hS
  rw [← h14] at hrS
  have hq : s.regs.r10.toBitVec &&& F.mask = BitVec.ofNat 64 (slotOf y F d) := by
    apply BitVec.eq_of_toNat_eq
    rw [hT.mask, slot_index (by have := hT.le; lia), BitVec.toNat_ofNat, ← hT.half, h10]
    have := hT.lt; lia
  have hslot : F.base + BitVec.ofNat 64 (slotOf y F d) <<< 4 = F.base + BitVec.ofNat 64 (16 * slotOf y F d) := by
    rw [BitVec.add_comm, slot_addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hT.lt; lia)]
  have hacc : WrOK F.base (16 * 2 ^ e) := by
    have := B.acc.2.2.2.1
    unfold FarImg.acc at this
    rw [← hC.len, hT.len] at this
    rw [show 16 * 2 ^ e = 8 * (2 * 2 ^ e) by lia, hC.base]; exact this
  have hwr := ConLecheX86.Hand.Prove.F1.Far.slot_wr hacc hT.lt (by lia)
  have hr0 : RdOK (F.base + BitVec.ofNat 64 (16 * slotOf y F d)) 8 := (RdOK.of_wr hwr).within (by simp)
  have hr1 : RdOK (F.base + BitVec.ofNat 64 (16 * slotOf y F d) + 8#64) 8 := (RdOK.of_wr hwr).within (by rw [BitVec.add_comm, BitVec.add_sub_cancel]; decide)
  simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
  rw [← h14]
  have w5 := (hstk 40 (by lia) (by lia)).2
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 40 = s.regs.rsp.toBitVec - 8#64 by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at w5
  have e40 : t.regs.rsp.toBitVec - 40#64 = s.regs.rsp.toBitVec - 8#64 := by rw [hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [e40]
  xstep 6
  rw [hq, hslot, slot_split F.base hT.fits]
  have hent := hok.ent (slotOf y F d) hT.fits
  have hnext : (BitVec.ofNat 64 (slotOf y F d) + 1#64).toNat % (F.ws.length / 2) = slotOf y F (d + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← slot_succ]
    have := hT.lt; congr 1; lia
  have hlw : lowWord y true n = y.κ + 4 + 8 * n := rfl
  have hmeas : (F.ws.length - (d + 1)) * (n + 2) + (n + 2) = (F.ws.length - d) * (n + 2) := by
    rw [← Nat.succ_mul]; congr 1; have := hT.go hway; have := hT.len; lia
  obtain ⟨hcan, -⟩ := canon_take hdig (by lia)
  have htl : (y.a.L.take n).length = n := by rw [List.length_take]; have := hdig.1; lia
  xrun hk
  ·
    rename_i h0
    xcut (.none true n F fs d)
    · exact ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨e8, e9, e7⟩, hfar, hway, h0, rfl, hn19, hdig, hval, hdi⟩
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits, e40]
      xsep hm
    · show 1 < 2 ^ 40 + (F.ws.length - d) * (n + 2); lia
  ·
    rename_i h0 hw
    have h0 : F.ws.getD (2 * slotOf y F d + 1) 0#64 ≠ 0#64 := by simpa using h0
    have hlow : (F.ws.getD (2 * slotOf y F d + 1) 0#64).toNat % 2 ^ 32 = lowWord y true n := (low_eq (by lia)).mp (hw.trans (by rw [e9]))
    obtain ⟨-, h2, -⟩ | ⟨-, -, ds, hds, -, -⟩ := hent h0
    · lia
    rw [hlow, hlw, show (y.κ + 4 + 8 * n) / 8 = n by lia] at hds
    xcut (.bytes n F fs d 0)
    · refine ⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, ?_, hC, ⟨hn19, hdig, hval⟩, e9, e7, hfar, hway, ?_, rfl, by lia, ?_, ds, hds, by rw [List.take_zero, List.take_zero], hlow, by simp⟩
      · show s.regs.rsp.toBitVec - 8#64 = _; exact e40.symm
      · show (BitVec.ofNat 64 (slotOf y F d)).toNat = _; rw [BitVec.toNat_ofNat]; have := hT.lt; lia
      · show s.regs.rdi.toBitVec = _; rw [hdi]
    · simp only [Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits, e40, ← show s.regs.r8.toBitVec = BitVec.ofNat 64 (kindWord y + 8) from e8]
      xsep hm
    · show 2 ^ 40 + (F.ws.length - d) * (n + 2) - 1 - 0 < 2 ^ 40 + (F.ws.length - d) * (n + 2); lia
  ·
    rename_i h0 hw
    have h0 : F.ws.getD (2 * slotOf y F d + 1) 0#64 ≠ 0#64 := by simpa using h0
    have hway' := hway.next hT.fits h0 fun x hx => by
      rw [hval]
      exact dec_long_ne hent (by lia) hcan (by rw [htl]; lia) (fun e _ => ne_of_beq_false hw (by rw [e9]; exact (low_eq (by lia)).mpr (by rw [e, htl, hlw]))) hx
    xcut (.llook n F fs (d + 1))
    · exact ⟨⟨⟨B.args, B.acc, B.stk, B.saved, by first | rfl | exact B.df, B.kept, B.rsi, B.rdi, B.rdx, B.le, B.nolf, B.parse⟩, hsp, hC⟩, ⟨hn19, hdig, hval⟩, ⟨e8, e9, e7⟩, hfar, hway', hnext⟩
    · simp only [M2, Core, GCells, IdCells, FarCells, ConLecheX86.Hand.Prove.F1.Far.FarImg.words]
      rw [← h14, slot_split F.base hT.fits, e40]
      xsep hm
    · show 2 ^ 40 + (F.ws.length - (d + 1)) * (n + 2) < 2 ^ 40 + (F.ws.length - d) * (n + 2); lia

end ConLecheX86.F2.Prove.F1.Gap.PsId
