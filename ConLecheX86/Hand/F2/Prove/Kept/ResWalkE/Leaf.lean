import ConLecheX86.Hand.F2.Prove.Kept.ResWalkE.Run
import ConLecheX86.Hand.F2.Prove.Kept.MarkByte

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.E
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

omit [XHost] in
/-- No mark is made yet. -/
theorem Marks.refl {x : RArgs} (h : ArenaOK2 { x.st with res := x.vis } x.us) : Marks x x.vis x.us := ⟨h, FreshW.refl _ _⟩

/-- The registers kept, at the entry's stack pointer. -/
theorem EntR.saved {t s : MachineData} (h : EntR t s) : Kraken.X64.SysV.SavedRegs t s := ⟨h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15⟩

/-- **The node is resolved**: its own bit is cleared, and the call comes back. -/
theorem r_leaf {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (vis : HSet) (us : List (BitVec 32)) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.leaf vis us) := by
  xenter hk
  obtain ⟨hs, hst, hres, hmk⟩ := hpre
  obtain ⟨v, hv⟩ := viewE_of_decodeE hst.dec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hwu, hcap32⟩ := units_of hst hmk
  have hh3 := node_room hst hv
  have hw3 : 0 < ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * us.length) := by rw [h15, hwu]; exact hst.wrB
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  have hW : WrOK (s.regs.r15.toBitVec + s.regs.rdi.toBitVec * 4#64 + 1#64) 1 := by rw [h15]; exact hst.kw.mark (viewE?_some.mp hv) hdi
  have hR : RdOK s.regs.rsp.toBitVec 8 := by
    rw [hrs]
    have := hst.stk.guard (slack := 0) (by have := hst.stk.1; omega)
    simpa using this.1
  try simp only [Handle] at hdi hh3
  have hix : s.regs.rdi.toBitVec.toNat < us.length := by omega
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15]
  xrun hk
  xend
  rw [ConLecheX86.Hand.F2.Prove.Kept.ResMark.putU_mark, hdi] at hm
  refine .inl ⟨rfl, by rw [← hrs], ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hdx, hax, vis.insert x.h, us.set x.h (us.getD x.h 0#32 &&& ~~~1024#32), hres, ArenaOK2.mark hst.wf hmk.1 hent,
    FreshW.mark hmk.2 hent (by simp only [Handle]; omega), ?_⟩
  unfold rwCells
  rw [← hrs, ← h14, ← h15]
  xsep hm

/-- **A number's literal.** -/
theorem r_nat {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.nat w) := by
  xenter hk
  obtain ⟨hs, hst, hv⟩ := hpre
  have hs0 := hs
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hS : RdOK s.regs.r14.toBitVec 4096 := h14 ▸ hst.rdS
  have hrw := crGo_nat (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hst.new hv
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15]
  xrun hk
  · rename_i hz
    have hF : x.lN = false := by rw [← hst.l0]; exact lit_bit0.mp hz
    xcut (.no x.vis x.us)
    · exact ⟨hs0.saved, hdf, hdx, by unfold RwRes; rw [hrw, hF]; rfl, Marks.refl hst.ar⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm
  · rename_i hz
    have hF : x.lN = true := by
      rw [← hst.l0]
      cases hb : x.lit.getLsbD 0
      · exact absurd (lit_bit0.mpr hb) (beq_eq_false_iff_ne.mp hz)
      · rfl
    xcut (.leaf x.vis x.us)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩, hst, by unfold RwRes; rw [hrw, hF]; rfl, Marks.refl hst.ar⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm

/-- **A string's literal**: the flag of its kind. -/
theorem r_str {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (w : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.str w) := by
  xenter hk
  obtain ⟨hs, hst, hv, hkind⟩ := hpre
  have hs0 := hs
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hst.wf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  have hcap := hst.wf.cap_le
  have hw3 : 6 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ hst.wrB
  have hS : RdOK s.regs.r14.toBitVec 4096 := h14 ▸ hst.rdS
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  try simp only [Handle] at hdi hs1 hs2
  have hix : s.regs.rdi.toBitVec.toNat + 3 < x.us.length := by omega
  have hcap32 : x.us.length ≤ 2 ^ 32 := by omega
  have hrw := crGo_str (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hst.new hv
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15]
  xrun hk
  · rename_i hz
    rw [hdi] at hz
    have hF : litFlagAt x.lS w = false := (lit_kind_test hst.l1 hkind).mp hz
    xcut (.no x.vis x.us)
    · exact ⟨hs0.saved, hdf, hdx, by unfold RwRes; rw [hrw, hF]; rfl, Marks.refl hst.ar⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm
  · rename_i hz
    rw [hdi] at hz
    have hF : litFlagAt x.lS w = true := by
      cases hb : litFlagAt x.lS w
      · exact absurd ((lit_kind_test hst.l1 hkind).mpr hb) (beq_eq_false_iff_ne.mp hz)
      · rfl
    xcut (.leaf x.vis x.us)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩, hst, by unfold RwRes; rw [hrw, hF]; rfl, Marks.refl hst.ar⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm

/-- **A constant**: its name is known. -/
theorem r_const {k : Nat} (hk : XInfixAt code k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (c us : Nat) :
    (cuts n x R ra t).Region (SetOut x R ra t) (.const c us) := by
  xenter hk
  obtain ⟨hs, hst, hv, hc, hdn, hfld⟩ := hpre
  have hs0 := hs
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hst.wf.span c ec hec
  have hlen : x.us.length = x.st.cap := hst.ar.len
  have htop := hst.wf.top_le
  have hcap := hst.wf.cap_le
  have hh3 := node_room hst hv
  obtain ⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩ := hs
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ hst.wrB
  have hdi : s.regs.rdi.toBitVec.toNat = x.h := by rw [hrdi]; exact hst.rdi
  try simp only [Handle] at hdi hc1 hc2 hc hh3
  have hix : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by omega
  have hcap32 : x.us.length ≤ 2 ^ 32 := by omega
  obtain ⟨C, hC⟩ : ∃ C, BitVec.setWidth 64 (x.us.getD (s.regs.rdi.toBitVec.toNat + 2) 0#32) = C := ⟨_, rfl⟩
  have hCn : C.toNat = c := by rw [← hC, hdi]; exact rd_unit64 hfld (by omega)
  have hixC : C.toNat + 4 < x.us.length := by omega
  have hrw := crGo_const (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hst.new hv
  have hN := hst.name c hdn
  show wpS _ _ _ _ (Satisfies (OutMem x R ra t x.us))
  unfold OutMem rwCells
  rw [← hrs, ← h14, ← h15]
  xstep
  rw [hC]
  xrun hk
  · rename_i hz
    rw [hCn] at hz
    have hF : (x.V.findV { x.st with res := {} } c).isSome = true :=
      hN.mp (fun h0 => (beq_eq_false_iff_ne.mp hz) ((unit_zero_iff x.us (c + 4)).mpr h0))
    xcut (.leaf x.vis x.us)
    · exact ⟨⟨hrs, hbx, hbp, h12, h13, h14, h15, hrdi, hdf, hdx, hax⟩, hst, by unfold RwRes; rw [hrw, hF]; rfl, Marks.refl hst.ar⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm
  · rename_i hz
    rw [hCn] at hz
    have hF : (x.V.findV { x.st with res := {} } c).isSome = false := by
      cases hb : (x.V.findV x.st c).isSome
      · exact hb
      · exact absurd ((unit_zero_iff x.us (c + 4)).mp hz) (hN.mpr hb)
    xcut (.no x.vis x.us)
    · exact ⟨hs0.saved, hdf, hdx, by unfold RwRes; rw [hrw, hF]; rfl, Marks.refl hst.ar⟩
    · unfold OutMem rwCells; rw [← hrs, ← h14, ← h15]; xsep hm

end ConLecheX86.F2.Prove.Kept.Fresh.E
