import ConLecheX86.F2.Flush.Rehash.Const2
import ConLecheX86.F2.Flush.Rehash.Rd64
import ConLecheX86.Prove.Store.GenVarLemmas
import ConLecheX86.F2.Store.GenBehind
import ConLecheX86.F2.Flush.Rehash.ProbeApp2
import ConLecheX86.FlushCone.Prove.Cap16.RehashGProbe

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.Cap16
open ConLecheX86.Prove.Store.GenVar
open ConLecheX86.Hand.Prove.Store.HotSeq (placeOf left left_succ left_low4 left_above left_lo)

namespace ConLecheX86.F2.Flush.Rehash

/-- **The payload units of the node at `h`, on the cut image**:
from the entry's `PayloadOK2` through the arena cut's kept units (`w1`, `w3`, `chunk`, `big`, `hdr`). -/
theorem payload_at_cut2 {st : Store} {P sb : Nat} {h : Handle} {us0 us : List (BitVec 32)} {v : Node}
    (hpay : PayloadOK2 st us0) (hv : st.node? h = some v) (hvc : (cutTo st P).node? h = some v)
    (hA : ArenaCut2 (cutTo st P) P sb us0 us) :
    (genFixed v = true → u64At us (h + 2) = genW1 v ∧ (genKey3 v = true → u64At us (h + 6) = genW3 v)) ∧
    (genVar v = true → ChunkKeyAt2 us h v) ∧
    (∀ n, v = .e (.natLit n) → 2 ^ 64 ≤ n →
      u64At us (h + 2) = BitVec.ofNat 64 (h + 6) ∧ u64At us (h + 6) = 29#64) ∧
    NatBitOK (hdrAt us h) v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hf
    obtain ⟨h1, h3⟩ := hpay.fixW2 h v hv hf
    refine ⟨?_, fun hk => ?_⟩
    · rw [hA.w1 h v hvc (small_false_of_fixed hf)]; exact h1
    · rw [hA.w3 h v hvc hk]; exact h3 hk
  · intro hg j hj
    rw [hA.chunk h v hvc hg j hj]; exact hpay.key2 h v hv hg j hj
  · intro n hn hb
    rw [hn] at hv hvc
    obtain ⟨h1, h2⟩ := hpay.bigLink2 h n hv hb
    refine ⟨?_, ?_⟩
    · rw [hA.w1 h _ hvc rfl]; exact h1
    · rw [hA.big h n hvc hb]; exact h2
  · unfold hdrAt
    rw [hA.hdr h v hvc]
    exact hpay.natBit2 h v hv

/-- The first look is below the hash's end. -/
theorem gprobe_room {g : GenImg} (h : g.n ≤ 2 ^ 31) : (65 - placeOf 0) * 2 ^ 34 + 2 * (g.seqLen - 0) < MH - 1 := by
  unfold GenImg.seqLen MH placeOf
  omega

/-- One step further inside a home, or round the ring. -/
theorem gprobe_on_room {n d : Nat} (hd : d + 1 < n) :
    (65 - placeOf (d + 1)) * 2 ^ 34 + 2 * (n - (d + 1)) < (65 - placeOf d) * 2 ^ 34 + 2 * (n - d) - 1 := by
  unfold placeOf
  omega

/-- The next home: below the step that ends the last one. -/
theorem gfar_room {n d c : Nat} (h16 : (d + 1) % 8 = 0) (hn : d + 1 < 528) (hd : d + 1 < n) (hc : c ≤ 2 ^ 31) :
    (65 - placeOf (d + 1)) * 2 ^ 34 + 2 ^ 33 + 2 + c < (65 - placeOf d) * 2 ^ 34 + 2 * (n - d) - 1 := by
  unfold placeOf
  omega

/-- The tag byte, as the machine reads it. -/
theorem tagByte {us : List (BitVec 32)} {h t : Nat} (ht : fld (hdrAt us h) 0 8 = t) : BitVec.setWidth 8 (us.getD h 0#32) = BitVec.ofNat 8 t := by
  apply BitVec.eq_of_toNat_eq
  simp only [ConLecheX86.Prove.Store.fld, hdrAt, BitVec.toNat_setWidth, Nat.pow_zero, Nat.div_one, Nat.reducePow] at ht
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  show (us.getD h 0).toNat % 2 ^ 8 = t % 2 ^ 8
  have := (us.getD h 0).isLt
  omega

/-- `testl %edx, %edx; jns`: the hash's top bit says whether the node is a chunk. -/
theorem hash_sign (v : Node) {r : BitVec 64} (hr : r.toNat = hash32 v) : (BitVec.setWidth 32 r).msb = genVar v := by
  have h1 := hash32_lt v
  rw [BitVec.msb_eq_decide, BitVec.toNat_setWidth, hr, Nat.mod_eq_of_lt h1]
  unfold hash32
  cases genVar v <;> simp <;> omega

/-- A chunk's key begins three words in for a big number (tag 9), at the node for the others. -/
theorem off_of_tag {v : Node} (hv : genVar v = true) : genOff v = if tagOf v = 9 then 3 else 0 := by
  rcases var_cases hv with ⟨n, rfl, -⟩ | ⟨ls, rfl⟩ | ⟨y, rfl⟩ | ⟨b, rfl⟩ <;> rfl

theorem tagOf_lt8 (v : Node) : tagOf v < 256 := by
  cases v with
  | e e => cases e <;> simp [tagOf]
  | l l => cases l <;> simp [tagOf]
  | n n => cases n <;> simp [tagOf]
  | _ => simp [tagOf]

/-- Word 3 is key where the text says so: a let, a projection, a numbered name. -/
theorem key3_by_tag (v : Node) : genKey3 v = (tagOf v == 8 || tagOf v == 11 || tagOf v == 26) := by
  cases v with
  | e e => cases e <;> rfl
  | l l => cases l <;> rfl
  | n n => cases n <;> rfl
  | _ => rfl

/-- One word into the fold, as the text computes it. -/
theorem foldW_reg (x w : BitVec 64) :
    (w + x) * 18446744072069020081#64 ^^^ ((w + x) * 18446744072069020081#64) >>> 32 = foldW x w := by
  unfold foldW
  rw [BitVec.add_comm, show HCK = 18446744072069020081#64 by decide]

variable [XHost]

set_option maxHeartbeats 4000000 in
/-- The hash becomes T_GEN's home slot. -/
theorem r_gen {k : Nat} (hk : XInfixAt code2 k) (x : Args2) (R : SepProp) (ra : Int64) (t : MachineData)
    (img : StoreImg2) (g : GenImg) (h sz : Nat) (v : Node) :
    (cuts2 x R ra t).Region (capRehashC2.Outcome 16 x R ra t) (.gen img g h sz v) := by
  xenter hk
  obtain ⟨hregs, hinv, ⟨hv, hnl⟩, hunits, hlt, ⟨hrax, hrdx, hrsi, hinGen⟩⟩ := hpre
  obtain ⟨⟨hrsp, hsaved, hdf, hkept, hacc, hretok, hargs⟩, hrdi, hr8, hr9, hle, htiles⟩ := hregs
  have hargsF := hargs
  have haccF := hacc
  obtain ⟨⟨hwS, hwB, hwA, hwL, hwP, hwV⟩, hG⟩ := hacc
  have hlgp : 1 ≤ g.lg := hinv.tables.tgen.lg_pos
  have hlgl : g.lg ≤ 56 := hinv.tables.tgen.lg_le
  simp only [cutCells2, StoreCells2, GenCells]
  xrun hk
  xcut (Cut2.gprobe img g h sz 0 v)
  · refine ⟨⟨⟨hrsp, hsaved, hdf, hkept, haccF, hretok, hargsF⟩, hrdi, hr8, hr9, hle, htiles⟩, hinv, ⟨hv, hnl⟩, hunits, hlt,
      { rax := ?_, r11 := ?_, rdx := hrdx, rsi := hrsi, rcx := ?_, inGen := hinGen,
        miss := fun e he => absurd he (Nat.not_lt_zero e) }⟩
    · rw [shamt8 (Nat.le_trans (by decide) hinv.tables.tgen.flg_ge3) (Nat.le_trans hinv.tables.tgen.flg_le hlgl), hrax]
      exact hinv.tables.tgen.first_step v
    · rfl
    · show BitVec.setWidth 32 520#64 = left 0
      decide
  · simp only [cutCells2, StoreCells2, GenCells]
    xsep hm
  · exact room_lt (gprobe_room hinv.tables.tgen.n_le)

end ConLecheX86.F2.Flush.Rehash
