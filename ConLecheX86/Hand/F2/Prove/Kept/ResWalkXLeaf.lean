import ConLecheX86.Hand.F2.Prove.Kept.ResWalkXRun
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.X
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

variable [XHost]

theorem r_nat {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (w : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.nat w) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hv⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  have hS : RdOK s.regs.r14.toBitVec 4096 := h14 ▸ hrS
  have hrw := crGo_nat (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hnv hv
  xrun hk
  · rename_i hz
    have hF : x.lN = false := by rw [← hl0]; exact lit_bit0.mp hz
    xcut (Cut.no x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrw, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm
  · rename_i hz
    have hF : x.lN = true := by
      rw [← hl0]
      cases hb : x.lit.getLsbD 0
      · exact absurd (lit_bit0.mpr hb) (beq_eq_false_iff_ne.mp hz)
      · rfl
    xcut (Cut.mark x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrw, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm

theorem r_str {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (w : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.str w) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hv, hkind⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 6 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  simp only [Handle] at hs1 hs2
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ RdOK.of_wr hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := h14 ▸ hrS
  have hh : x.h + 4 ≤ x.us.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have hrw := crGo_str (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hnv hv
  xrun hk
  · rename_i hz
    rw [hbx] at hz
    have hF : litFlagAt x.lS w = false := (lit_kind_test hl1 hkind).mp hz
    xcut (Cut.no x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrw, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm
  · rename_i hz
    rw [hbx] at hz
    have hF : litFlagAt x.lS w = true := by
      cases hb : litFlagAt x.lS w
      · exact absurd ((lit_kind_test hl1 hkind).mpr hb) (beq_eq_false_iff_ne.mp hz)
      · rfl
    xcut (Cut.mark x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrw, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm

theorem r_const {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c us : Nat) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) (.const c us) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩,
    ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, hv, hc, hdn, hfld⟩ := hpre
  simp only [ArmMem, rwCells] at hmem ⊢
  rw [← h14, ← h15]
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  obtain ⟨ec, hec, hwc⟩ := name_units hdn
  obtain ⟨hc1, hc2⟩ := hwf.span c ec hec
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 6 ≤ ent.node.units := by rw [hentv]; simp [Node.units, Node.small, Node.words]
  simp only [Handle] at hs1 hs2 hc1 hc2 hc
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := h15 ▸ RdOK.of_wr hwB
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  have hcw : c + 5 < x.us.length := by omega
  simp only [Handle] at hh hh32
  have hcr : (BitVec.setWidth 64 (x.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = c := by
    rw [hbx]; exact rd_unit64 hfld (by omega)
  have hrw := crGo_const (st := { x.st with res := {} }) (V := x.V) (lN := x.lN) (lS := x.lS) hnv hv
  have hN := hname c hdn
  xrun hk
  · rename_i hz
    rw [hcr] at hz
    have hF : (x.V.findV { x.st with res := {} } c).isSome = false := by
      cases hb : (x.V.findV x.st c).isSome
      · exact hb
      · exact absurd ((unit_zero_iff x.us (c + 4)).mp hz) (hN.mpr hb)
    xcut (Cut.no x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrw, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm
  · rename_i hz
    rw [hcr] at hz
    have hF : (x.V.findV { x.st with res := {} } c).isSome = true :=
      hN.mp (fun h0 => (beq_eq_false_iff_ne.mp hz) ((unit_zero_iff x.us (c + 4)).mpr h0))
    xcut (Cut.mark x.vis x.us)
    · exact ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hn, hwB, hrS, hstk, hg, hnv, hal⟩, by unfold RwRes; rw [hrw, hF]; rfl, har, FreshW.refl _ _⟩
    · simp only [ArmMem, rwCells]; rw [← h14, ← h15]; xsep hm

end ConLecheX86.F2.Prove.Kept.Fresh.X
