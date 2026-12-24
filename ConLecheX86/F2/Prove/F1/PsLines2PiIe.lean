import ConLecheX86.F2.Prove.F1.PsLines2LineH
import ConLecheX86.F2.Prove.F1.PsLines2PiTy

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Parse ConLecheX86.Prove.Store ConLecheX86.Prove.F1.Apply
open_if_ns ConLecheX86.F2.Prove.F1.Apply
open ConLecheX86.F2.Prove.F1.PsView
open ConLecheX86.Prove.F1.PsView (LineAt LinesAt nilBytes)
open ConLecheX86.Prove.F1.PsLines (off off_succ off_lt in_bytes Win win_cmp win_head win_join adr lineInv_in win_prefix win_ovl_ie win_lend win_app' bytesU_take_length nlf_bytesU nat_text lamPre lamPre_length_ie nat_in_line rd_at_off)
open ConLecheX86.Prove.F1.Canon
open ConLeche.Frontend (ExprRec LineRec BinderInfoRec)
open ConLecheX86.Prove.F1.Swar

namespace ConLecheX86.F2.Prove.F1.PsLines2
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F1

variable {V : Tables2} {W : RestView} [XHost]

set_option maxHeartbeats 4000000 in
theorem pt_ie {k : Nat} (hk : XInfixAt code k) (LG : LGT)
    (room : Room) (dc : Nat) (x : LsArgs V (withTab W)) (tk : Nat) (R : SepProp) (ra : Int64) (t : MachineData) (j : Nat) (p : PState)
    (q : PImg V (withTab W)) (g : Rd) {T : MachineState → Prop} (hgen : GenH LG room dc x R ra t j p q T) (hend : PiEndH LG room dc x tk R ra t j p q T)
    (b : Bool) (g' : Rd) (P : List UInt8) (bi : BinderInfoRec) (v1 v3 : Nat) :
    (ptcuts LG room dc x tk R ra t j p q g).Region (fun st => Runs st.pc st.data T) (.ie b g' P bi v1 v3) := by
  xenter hk
  obtain ⟨hF, hT, hv1, hv3, hc1, hc3, hsi, hdi, hdx, hw⟩ := hpre
  have hI0 : IeF b LG room dc x tk t j p q g g' P bi v1 v3 s := ⟨hF, hT, hv1, hv3, hc1, hc3, hsi, hdi, hdx, hw⟩
  obtain ⟨n, d1, d2, hn3, hn9, hoff, hie, hfn, hsound⟩ := hF.regs.2.2.2.sound
  have hbp := hF.regs.1.2.2.2.2.2.2.1
  have h10 := hF.r10
  have hrm := hF.inb (c := 64) (by lia)
  have r0 : X86WP.MemRd (Satisfies (LoopMem dc x R ra t q g' s.regs.rsp.toBitVec)) s.regs.rdx.toBitVec .W64 (win x.L (off x.ls j + P.length)) :=
    hF.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec 0 .W64 (by decide) hdx
  have k0 := hF.rdok 0 8 (by decide) hdx
  have hS : ∀ c : Nat, 8 ≤ c → s.regs.rdx.toBitVec + s.regs.r10.toBitVec + BitVec.ofNat 64 c =
      x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n + c - 8)) := by
    intro c hc
    obtain ⟨c', rfl⟩ : ∃ c', c = 8 + c' := ⟨c - 8, by lia⟩
    have e0 : BitVec.ofNat 64 (8 + c') = 8#64 + BitVec.ofNat 64 c' := by rw [BitVec.ofNat_add]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + (8#64 + BitVec.ofNat 64 c') = y + (BitVec.ofNat 64 n + BitVec.ofNat 64 c') := by
      intro y; generalize BitVec.ofNat 64 n = N; generalize BitVec.ofNat 64 c' = C; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    rw [h10, hoff, sext_off hn3 hn9, hdx, e0, e1, BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2; lia
  have hS7 : s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 7#64 = x.base + BitVec.ofNat 64 (off x.ls j + P.length + (n - 1)) := by
    rw [h10, hoff, sext_off hn3 hn9, hdx]
    have e1 : ∀ y : BitVec 64, y + (BitVec.ofNat 64 n - 8#64) + 7#64 = y + (BitVec.ofNat 64 n - 1#64) := by
      intro y; generalize BitVec.ofNat 64 n = N; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have e2 : BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    rw [e1, e2, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have r1 := hF.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec (n - 1) .W64 (by simp only [Width.bytes]; lia) hS7
  have k1 := hF.rdok (n - 1) 8 (by lia) hS7
  have hS15 := hS 15 (by lia)
  have r2 := hF.rd (R := R) (ra := ra) (g' := g') s.regs.rsp.toBitVec (n + 15 - 8) .W16 (by simp only [Width.bytes]; lia) hS15
  have k2 := hF.rdok (n + 15 - 8) 2 (by lia) hS15
  xrun hk stops ["ps_lines__gen", "ps_lines__pi_mk"]
  · xcut (.ieread b g' P bi v1 v3)
    · exact ⟨hF.same, hT, hv1, hv3, hc1, hc3, hsi, hdi, hdx, hw⟩
    · exact hm
    · cases b <;> exact Nat.lt_succ_self _
  · xcut (.ieread b g' P bi v1 v3)
    · exact ⟨hF.same, hT, hv1, hv3, hc1, hc3, hsi, hdi, hdx, hw⟩
    · exact hm
    · cases b <;> exact Nat.lt_succ_self _
  · exact exit_end fun m hm => hgen g' _ (hF.same).regs hm
  ·
    rename_i h1 h2 h3
    obtain ⟨hw7, hd1⟩ := kIe_of8 (L := x.L) (o := off x.ls j + P.length) (by lia) (h1.trans (hbp.trans hie))
    have hcol : x.L[off x.ls j + P.length + 7 - 1]'(by lia) = 0x3A#8 := win_byte (i := 6) hw7 (by decide) (by lia)
    have hN := ((hsound x.L (off x.ls j + P.length + 7) (by lia) (by lia) hcol hd1).1 (by
      rw [show off x.ls j + P.length + 7 + n - 8 = off x.ls j + P.length + (n - 1) by lia]; exact h2)).numAt
    have hF1 := hF.app hw7 (by decide)
    have ho : off x.ls j + (P ++ kIe).length = off x.ls j + P.length + 7 := by rw [List.length_append]; rfl
    obtain ⟨sI, hl, hI, hF2⟩ := hF1.num (n := n) (v := p.exprs.size) (by rw [ho]; exact hN) (by lia)
    have h2' : kEnd1.length = 1 := rfl
    have hPl : off x.ls j + (P ++ kIe ++ sI).length = off x.ls j + P.length + (n + 15 - 8) := by
      rw [List.length_append, ← Nat.add_assoc, ho, hl]; lia
    have hwE : Win (bytesU x.L) (off x.ls j + (P ++ kIe ++ sI).length) (kEnd1 ++ [10]) := by
      rw [hPl]; exact win_cmp (w := .W16) (n := 2) (by lia) rfl rfl h3 (by decide)
    obtain ⟨⟨nn, hst⟩, hoffn, hlen⟩ := piStep (room := room) hF.lines hF.lt hT hF.nlf hI (by
      rw [List.append_assoc (P ++ kIe ++ sI)]; exact win_app' hF2.win hwE rfl)
    refine exit_end fun m hm => hend g' nn bi v1 v3 _ (hF.regs.1.same rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ rfl) hF.regs.2.2.2.mid hF.cnt hlen hst hv1 hv3 hc1 hc3 hsi hdi ?_ hm
    show s.regs.rdx.toBitVec + s.regs.r10.toBitVec + 17#64 = _
    rw [show (17#64) = BitVec.ofNat 64 17 from rfl, hS 17 (by lia), hoffn, hl]
    congr 2; lia

end ConLecheX86.F2.Prove.F1.PsLines2
