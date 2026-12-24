import ConLecheX86.F2.Prove.F9.LpOut
import ConLecheX86.F2.Prove.F9.LpCode2
import ConLecheX86.Prove.F9.LpFacts
import ConLecheX86.Prove.F11.Slot

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp ConLecheX86.Prove.Walk
open ConLecheX86.F2.Prove.F9.LpCode

namespace ConLecheX86.F2.Prove.F9.Lp
open_if_ns ConLecheX86.Prove.F9.Lp

/-- The put of a true answer keeps what the area keeps. -/
theorem aok_put {ans : Handle → Option Bool} {x : LArgs} {aws : List (BitVec 64)} (hok : AOK ans x aws)
    {key : BitVec 64} (hans : ans key.toNat = some true) :
    AOK ans x (wPut aws (kslot lpKind (slotOf key)) key x.gen 1#32) := by
  obtain ⟨hl, hm, hs, hlive⟩ := hok
  have hi := slotOf_lt key
  have hj : 2 * kslot lpKind (slotOf key) + 1 < aws.length := by rw [hl]; exact slot_lt6 key
  refine ⟨by rw [length_wPut]; exact hl, memo_put hm hl (by decide) hi hans, stamps_put hs _ hj key 1#32, ?_⟩
  intro k hk hne
  exact LiveFrom.put_ne (hlive k hk hne) hne hi key x.gen 1#32

/-- The area words outside the 16-byte slot at byte `J`. -/
def MarkRest (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) : SepProp :=
  (a ↦₆₄* ws.take (J / 8)) ∗ ((a + BitVec.ofNat 64 J + 16#64) ↦₆₄* ws.drop (J / 8 + 2))

private theorem drop_cons' {ws : List (BitVec 64)} {i : Nat} (hi : i < ws.length) :
    ws.drop i = ws.getD i 0#64 :: ws.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem slot_split2 (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) :
    (a ↦₆₄* ws) = ((a + BitVec.ofNat 64 J) ↦₆₄ ws.getD (J / 8) 0#64) ∗
      (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ ws.getD (J / 8 + 1) 0#64) ∗ MarkRest a ws J) := by
  rw [words_cell a ws (J / 8) (by lia)]
  have e8 : 8 * (J / 8) = J := by lia
  rw [e8, drop_cons' (show J / 8 + 1 < ws.length from hJ), pointsToWords64_cons]
  have e16 : a + BitVec.ofNat 64 J + 8#64 + 8#64 = a + BitVec.ofNat 64 J + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e16, show J / 8 + 1 + 1 = J / 8 + 2 by lia]
  unfold MarkRest
  congr 1
  rw [sepConj_left_comm]

private theorem take_set_ge' {α : Type} (l : List α) {i n : Nat} (h : n ≤ i) (v : α) :
    (l.set i v).take n = l.take n := by
  apply List.ext_getElem (by simp only [List.length_take, List.length_set])
  intro m h1 h2
  simp only [List.length_take, List.length_set] at h1
  simp only [List.getElem_take, List.getElem_set]
  split <;> first | lia | rfl

private theorem drop_set_lt' {α : Type} (l : List α) {i n : Nat} (h : i < n) (v : α) :
    (l.set i v).drop n = l.drop n := by
  apply List.ext_getElem (by simp only [List.length_drop, List.length_set])
  intro m h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  split <;> first | lia | rfl

theorem markRest_set2 (a : BitVec 64) (ws : List (BitVec 64)) (J : Nat) (k W : BitVec 64) :
    MarkRest a ((ws.set (J / 8) k).set (J / 8 + 1) W) J = MarkRest a ws J := by
  unfold MarkRest
  rw [take_set_ge' _ (by lia), take_set_ge' _ (by lia), drop_set_lt' _ (by lia), drop_set_lt' _ (by lia)]

/-- **The two stores folded back**: the two cells after the text's stores, with the rest, are the area with the
slot's two words set. -/
theorem slot_join2 (a : BitVec 64) (ws : List (BitVec 64)) {J : Nat} (h16 : J % 16 = 0)
    (hJ : J / 8 + 1 < ws.length) (k W : BitVec 64) :
    ((a + BitVec.ofNat 64 J) ↦₆₄ k) ∗ (((a + BitVec.ofNat 64 J + 8#64) ↦₆₄ W) ∗ MarkRest a ws J) =
      (a ↦₆₄* (ws.set (J / 8) k).set (J / 8 + 1) W) := by
  have hl : J / 8 + 1 < ((ws.set (J / 8) k).set (J / 8 + 1) W).length := by
    simp only [List.length_set]; exact hJ
  rw [slot_split2 a _ h16 hl, markRest_set2]
  have g1 : ((ws.set (J / 8) k).set (J / 8 + 1) W).getD (J / 8) 0#64 = k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_self (by lia),
      Option.getD_some]
  have g2 : ((ws.set (J / 8) k).set (J / 8 + 1) W).getD (J / 8 + 1) 0#64 = W := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp only [List.length_set]; lia),
      Option.getD_some]
  rw [g1, g2]

variable [XHost]

set_option maxHeartbeats 1000000 in
theorem r_mark {k : Nat} (hk : XInfixAt codeGo k) (ans : Handle → Option Bool) (x : LArgs)
    (R : SepProp) (ra : Int64) (t : MachineData) (v : Node) (aws : List (BitVec 64)) :
    (gcuts ans x R ra t).Region ((lpGoC ans).Outcome 0 x R ra t) (.mark v aws) := by
  xenter hk
  obtain ⟨⟨hrs, hbx3, h123, h143, h153, hbp, hdf, hkept⟩, hent, hv, hans, haok⟩ := hpre
  have hent0 := hent
  obtain ⟨⟨h14, h15, hbx, h12, hdi, hwf, har, ⟨v', hv', hkd⟩, hps, hspec, hal, hmo, hst, hlo, hA⟩,
    ⟨hrB, hrP, hrL, hwG, hwA, hsa⟩, hal16, hlim, hretT⟩ := hent0
  have h12s : s.regs.r12.toBitVec = x.ps := by rw [h123]; exact h12
  have h14s : s.regs.r14.toBitVec = x.S := by rw [h143]; exact h14
  have h15s : s.regs.r15.toBitVec = x.B := by rw [h153]; exact h15
  have hbxs : s.regs.rbx.toBitVec = x.A + 6291456#64 := by rw [hbx3]; exact hbx
  have hrsp := t.regs.rsp.toBitVec.isLt
  have hlo32 : x.lo.toNat + 32 ≤ t.regs.rsp.toBitVec.toNat := by lia
  have e0 : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e1 : t.regs.rsp.toBitVec - 8#64 = s.regs.rsp.toBitVec + 16#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e2 : t.regs.rsp.toBitVec - 16#64 = s.regs.rsp.toBitVec + 8#64 := by rw [hrs]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have e3 : t.regs.rsp.toBitVec - 24#64 = s.regs.rsp.toBitVec := hrs.symm
  have hW : WrOK s.regs.rsp.toBitVec 32 := by
    have := (StackArea.guard (slack := 24) hsa (by lia)).2
    rw [e3] at this; exact this
  have hlive := rd_live2 hwf har hv
  have hw1 := Node.words_pos v
  have hh32 : (x.h : Nat) < 2 ^ 32 := by simp only [Handle] at *; lia
  have hkey : s.regs.rbp.toBitVec.toNat = x.h := hbp
  have haok' := aok_put (key := s.regs.rbp.toBitVec) haok (by rw [hkey]; exact hans)
  have hslot : s.regs.rbx.toBitVec + ((11400714819323198485#64 * s.regs.rbp.toBitVec) >>> 44 &&&
      18446744073709551600#64) = x.A + BitVec.ofNat 64 (16 * kslot lpKind (slotOf s.regs.rbp.toBitVec)) := by
    rw [hbxs, BitVec.add_comm, slot_addr6 _ _ hA]
  have hrdi : t.regs.rdi.toBitVec = s.regs.rbp.toBitVec := BitVec.eq_of_toNat_eq (by rw [hdi, hkey])
  have hpad : padT t = x.A + BitVec.ofNat 64 (16 * kslot lpKind (slotOf s.regs.rbp.toBitVec)) := by
    unfold padT; rw [← hbx3, hrdi]; exact hslot
  have hj := slot_lt6 s.regs.rbp.toBitVec
  have hrG : RdOK (s.regs.r14.toBitVec + 532#64) 4 := by rw [h14s]; exact RdOK.of_wr hwG
  simp only [Mem3, LpCells]
  rw [e1, e2, e3, e0, ← h14s, ← h15s, ← h12s]
  rw [← h12s] at hrP
  rw [← h14s] at hrL hwG
  rw [← h15s] at hrB
  have hrA : RdOK x.A (8 * aWords) := RdOK.of_wr hwA
  have hal' : aws.length = aWords := haok.1
  generalize hJ : kslot lpKind (slotOf s.regs.rbp.toBitVec) = J at hslot hj haok' hpad
  have hJ16 : (16 * J) % 16 = 0 := by lia
  have hJl : 16 * J / 8 + 1 < aws.length := by rw [hal']; lia
  have hJJ : 16 * J / 16 = J := by lia
  have hAw : WrOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := hwA.within (by
    rw [X86WP.bv_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]; lia)
  have hAr : RdOK (x.A + BitVec.ofNat 64 (16 * J)) 16 := RdOK.of_wr hAw
  have hjoin := ConLecheX86.Prove.F11.slot_join x.A aws hJ16 hJl s.regs.rbp.toBitVec x.gen 1#32
  rw [hJJ] at hjoin
  rw [hpad, ConLecheX86.Prove.F11.slot_split x.A aws hJ16 hJl]
  generalize hA' : x.A + BitVec.ofNat 64 (16 * J) = A at hslot hAw hAr hpad hjoin ⊢
  xrun hk
  xend
  have hm2 : m ⊨ Mem3 x R ra t (wPut aws J s.regs.rbp.toBitVec x.gen 1#32) := by
    simp only [Mem3, LpCells]
    rw [e1, e2, e3, e0, ← h14s, ← h15s, ← h12s, hpad, ← hjoin]
    xsep hm
  exact lp_ret3 (aws := wPut aws J s.regs.rbp.toBitVec x.gen 1#32) (b := true) (by lia)
    (by show s.regs.rsp.toBitVec + 32#64 = _; rw [e0]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)) hdf ⟨hbx3, rfl, h123, rfl, h143, h153⟩ hkept
    haok' hans rfl hm2

end ConLecheX86.F2.Prove.F9.Lp
