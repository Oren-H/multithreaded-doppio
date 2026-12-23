import ConLecheX86.F2.Prove.F9.PinsC.SubstAllLetProjBase
import ConLecheX86.F2.Prove.F9.PinsC.SubstAllPutMissLemmas
import ConLecheX86.F2.Gen.HideBV
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Link ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.Walk (MemoOK StampsLe slotOf kslot wKey wGen wRes aWords kSlots)

namespace ConLecheX86.F2.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.SCA
open_if_ns ConLecheX86.Prove.F9.PinsC.SCA.PM
open_if_ns ConLecheX86.F2.Prove.F9.PinsC ConLecheX86.F2.Prove.F9.PinsC.SCA.PM

theorem ml_unpack64_append32 (hi lo : BitVec 32) :
    unpack64 (hi ++ lo) = unpack32 lo ++ unpack32 hi := by
  simp only [unpack64, unpack32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext k hk
    simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
    split <;> first | (exfalso; omega) | rfl | (congr 1; omega)

theorem ml_pts32_pair_eq (a : BitVec 64) (lo hi : BitVec 32) :
    ((a ↦₃₂ lo) ∗ ((a + 4#64) ↦₃₂ hi)) = (a ↦₆₄ (hi ++ lo)) := by
  rw [pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo64_eq_pointsToBytes,
    ml_unpack64_append32, pointsToBytes_append]
  rfl

theorem ml_rd64 {P F : SepProp} {a ea : BitVec 64} {vs : List (BitVec 32)} {j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hea : ea = a + BitVec.ofNat 64 (4 * j)) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) ea .W64 (u64At vs j) := by
  subst hea
  have hj : j < vs.length := by omega
  rw [WordList.words32_cell a vs j hj, List.drop_eq_getElem_cons hb, X86WP.Heap.pointsToWords32_cons,
    sepConj_left_comm (X86WP.Heap.pointsToWords32 a (vs.take j)), ← sepConj_assoc, ml_pts32_pair_eq, sepConj_assoc] at h
  have hv : u64At vs j = vs[j + 1] ++ vs.getD j 0#32 := by
    unfold u64At
    congr 1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  rw [hv]
  exact MemRd.of_pts64 h

theorem ml_rd64_ix {P F : SepProp} {a idx : BitVec 64} {vs : List (BitVec 32)} {c j : Nat}
    (h : P ⊢ (X86WP.Heap.pointsToWords32 a vs) ∗ F) (hj : idx.toNat + c / 4 = j) (hc : c % 4 = 0) (hb : j + 1 < vs.length) :
    X86WP.MemRd (Satisfies P) (a + idx * 4#64 + BitVec.ofNat 64 c) .W64 (u64At vs j) :=
  ml_rd64 h (by rw [WordList.ix4_addr a idx c hc, hj]) hb

variable [XHost]

theorem ml_wpS_rd {p : Program} {Q : MachineData → Prop} {E : Int64 → MachineData → Prop} {s : MachineData}
    {P : SepProp} (a : BitVec 64) (w : Width) (v : w.type) (hr : MemRd (Satisfies P) a w v)
    (h : MemRd (Satisfies P) a w v → wpS p Q E s (Satisfies P)) : wpS p Q E s (Satisfies P) := h hr

set_option maxHeartbeats 8000000 in
theorem r_miss_let {k : Nat} (hk : XInfixAt code k) (T : Tables2) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) {ty v b : Handle}
    (hv : x.x.st.viewE? x.a.e = some (.letE ty v b)) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, hent0, hic⟩ := hpre
  have hent1 := hent0
  obtain ⟨hal, ⟨⟨h14x, h15x, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim⟩ := hent1
  obtain ⟨e0, e8, e16, e24, e32, e36, e40, e48, e56⟩ := fr_addr hsp
  have hwf := hq.img.wf
  have he32 : x.a.e < 2 ^ 32 := by obtain ⟨ent, hent⟩ := hen; exact lt32_of_ent hwf hent
  have hsl : x.x.lo.toNat + 1048576 ≤ x.x.lim.toNat := hq.slack
  have h56 : x.x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 56) h56
  have e56' : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e56'] at hfR hfW
  have h14s : s.regs.r14.toBitVec = x.x.S := by rw [h14]; exact h14x
  have h15s : s.regs.r15.toBitVec = x.x.B := by rw [h15]; exact h15x
  rw [← h14s, ← h15s] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  have hnode : x.x.st.node? x.a.e = some (.e (NodeE.letE ty v b)) := node?_of_viewE hv
  obtain ⟨ent, hent, hentn⟩ := node?_eq_some hnode
  have hspan := hq.img.wf2.span _ _ hent
  rw [hentn] at hspan
  have hsp2 : x.a.e + 8 ≤ x.x.st.top := by
    have := hspan.2
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
    omega
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hfld := (hq.img.arena.node _ ent hent).2
  rw [hentn] at hfld
  have hw1 : u64At x.x.img.us (x.a.e + 2) = pack ty v := hfld.1
  have htg : tagOf (Node.e (NodeE.letE ty v b)) = 8 := rfl
  have htr := tag_rd hq.img.arena hnode
  have htag : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 8#32 := by
    rw [h12, htr, htg] <;> rfl
  simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
  rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, ← h14s, ← h15s]
  refine ml_wpS_rd _ .W64 _ (ml_rd64_ix (F := ?Fr) (a := s.regs.r15.toBitVec) (idx := s.regs.r12.toBitVec)
    (vs := x.x.img.us) (c := 8) (j := x.a.e + 2) ?hP (by rw [h12]) rfl (by omega)) (fun hrd64 => ?_)
  case hP => xent
  xrun hk
  all_goals first
    | (xcut (.lett ty v b)
       · exact ⟨⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, hent0, hic⟩, hv⟩
       · simp only [Mem7, Pushed4, FrW, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
         rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, ← h14s, ← h15s]
         rw [hw1] at hm
         xsep hm)
    | (exfalso
       have h := ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) == 8#32) = false›
       rw [htag] at h
       exact absurd h (by decide))
    | (exfalso
       have h := ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 11#32›
       rw [htag] at h
       exact absurd h (by decide))

set_option maxHeartbeats 8000000 in
theorem r_miss_proj {k : Nat} (hk : XInfixAt code k) (T : Tables2) (N : Nat)
    (x : QArgs T SC0Args) (R : SepProp) (ra : Int64) (t : MachineData) {sn i y : Nat}
    (hv : x.x.st.viewE? x.a.e = some (.proj sn i y)) :
    (cuts T N x R ra t).Region ((scaB T N).Outcome 0 x R ra t) .miss := by
  xenter hk
  obtain ⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, hent0, hic⟩ := hpre
  have hent1 := hent0
  obtain ⟨hal, ⟨⟨h14x, h15x, ⟨⟨hdi, hsi, hdx, hn32, hr32, hen, hrv⟩, hnd, hrd, hmemo⟩, hq, hlo⟩, hN⟩,
    ⟨⟨hsa, hta, hea, hha, hwa⟩, -, harea⟩, hlim⟩ := hent1
  obtain ⟨e0, e8, e16, e24, e32, e36, e40, e48, e56⟩ := fr_addr hsp
  have hwf := hq.img.wf
  have he32 : x.a.e < 2 ^ 32 := by obtain ⟨ent, hent⟩ := hen; exact lt32_of_ent hwf hent
  have hsl : x.x.lo.toNat + 1048576 ≤ x.x.lim.toNat := hq.slack
  have h56 : x.x.lo.toNat + 56 ≤ t.regs.rsp.toBitVec.toNat := by omega
  obtain ⟨hfR, hfW⟩ := harea.guard (slack := 56) h56
  have e56' : t.regs.rsp.toBitVec - BitVec.ofNat 64 56 = s.regs.rsp.toBitVec := by rw [hsp]
  rw [e56'] at hfR hfW
  have h14s : s.regs.r14.toBitVec = x.x.S := by rw [h14]; exact h14x
  have h15s : s.regs.r15.toBitVec = x.x.B := by rw [h15]; exact h15x
  rw [← h14s, ← h15s] at hsa
  have hS4 := hsa.state
  have hBw := hsa.arena
  have hnode : x.x.st.node? x.a.e = some (.e (NodeE.proj sn i y)) := node?_of_viewE hv
  obtain ⟨ent, hent, hentn⟩ := node?_eq_some hnode
  have hspan := hq.img.wf2.span _ _ hent
  rw [hentn] at hspan
  have hsp2 : x.a.e + 8 ≤ x.x.st.top := by
    have := hspan.2
    simp only [Node.units, Node.small, Node.words, Bool.false_eq_true, ite_false] at this
    omega
  have hlen := hq.img.arena.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hfld := (hq.img.arena.node _ ent hent).2
  rw [hentn] at hfld
  have hw1 : u64At x.x.img.us (x.a.e + 2) = pack sn y := hfld.1
  have htg : tagOf (Node.e (NodeE.proj sn i y)) = 11 := rfl
  have htr := tag_rd hq.img.arena hnode
  have htag : BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 11#32 := by
    rw [h12, htr, htg] <;> rfl
  simp only [Mem7, Pushed4, FrM, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
  rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, ← h14s, ← h15s]
  refine ml_wpS_rd _ .W64 _ (ml_rd64_ix (F := ?Fr) (a := s.regs.r15.toBitVec) (idx := s.regs.r12.toBitVec)
    (vs := x.x.img.us) (c := 8) (j := x.a.e + 2) ?hP (by rw [h12]) rfl (by omega)) (fun hrd64 => ?_)
  case hP => xent
  xrun hk
  all_goals first
    | (xcut (.prj sn i y)
       · exact ⟨⟨hsp, h14, h15, hdf, hkept, hbx, hbp, h12, hent0, hic⟩, hv⟩
       · simp only [Mem7, Pushed4, FrW, QCells, StoreCells2, LimitCell, ConLecheX86.Prove.F9.PinsB.LimitCell]
         rw [e8, e16, e24, e32, e36, e40, e48, e56, e0, ← h14s, ← h15s]
         rw [hw1] at hm
         xsep hm)
    | (exfalso
       have h := ‹(BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) == 11#32) = false›
       rw [htag] at h
       exact absurd h (by decide))
    | (exfalso
       have h := ‹BitVec.setWidth 32 (BitVec.setWidth 8 (x.x.img.us.getD s.regs.r12.toBitVec.toNat 0#32)) = 8#32›
       rw [htag] at h
       exact absurd h (by decide))

end ConLecheX86.F2.Prove.F9.PinsC.SCA
