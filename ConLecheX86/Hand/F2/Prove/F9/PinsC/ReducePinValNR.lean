import ConLecheX86.F2.Prove.F9.PinsC.ReducePinValN
import ConLecheX86.Hand.F2.Prove.F9.ArmsIface2R
import ConLecheX86.Hand.F2.Prove.F9.PinsC.BridgeR
import ConLecheX86.Hand.F2.Prove.F9.PinsC.ReducePinCutsR

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env
open ConLecheX86.Prove.F9.Pin
open_if_ns ConLecheX86.F2.Prove.F9.Arms
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)
open ConLecheX86.Prove.F9.Decl (giveUpAt_of)
open ConLecheX86.Prove.F1.Decl (DeclImg DeclCells DeclRd RecAt LpsAt CVAt)
namespace ConLecheX86.F2.Prove.F9.PinsC.ReducePin
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F9 ConLecheX86.Prove.F9.PinsC ConLecheX86.Prove.F9.PinsC.ReducePin
variable [XHost]
section Regions
variable {A : ArmsIR} {k : Nat} (hk : XInfixAt code k) {T : Tables2} (H : RPHR A T)
  (x : AArgsR A RecK) (R : SepProp) (ra : Int64) (t : MachineData)
include hk H
set_option maxHeartbeats 4000000 in
/-- **`val`, Nat**: the view closed, `defeq(value, BI_VAL_REDUCE_NAT, 0)`, the view split again at the new state,
`rsi = BI_CERTVAR_NAT`, then `app`. -/
theorem kr_val_nat_pfR : ∀ (q : KG T) (xc : QX T) (cN : CInfoH), q.b = true →
    (kcutsR A x R ra t).Region (KPostR x R ra t) (.val q xc cN) := by
  intro q xc cN hb
  rcases q with ⟨b, cvF2, v, x0, F0⟩
  simp only at hb
  subst hb
  xenter hk
  obtain ⟨⟨hrsp, hbp, h14', h15', hdf, hkept, hrbx, h12, h13, hv32, hKC⟩, hSp, hstep, hrepc, hel, htg, hdi, hsi⟩ :=
    hpre
  have hKC' := hKC
  have hSp' := hSp
  have hel' := hel
  have htg' := htg
  obtain ⟨h14t, h15t, hk32, hrec, hr, hname, hlo, hneed, ⟨hA, hdacc⟩, hsa, hal⟩ := hKC
  obtain ⟨hS0, hB0, hst0, hV0, hlo0, hrep0, hqacc, hclose0, hmake0, -⟩ := hSp
  dsimp only at h12 h13 hv32 hr hname hS0 hB0 hst0 hV0 hlo0 hrep0 hqacc hclose0 hmake0 hstep hdi hsi htg
  simp only [calleeNeed] at hneed
  have h14 : s.regs.r14.toBitVec = x.S := by rw [h14']; exact h14t
  have h15 : s.regs.r15.toBitVec = x.B := by rw [h15']; exact h15t
  have hsp24 : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    rw [hrsp]; have := hsa.1; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h12' : s.regs.r12.toBitVec = 1#64 := by simpa using h12
  obtain ⟨g', hcl, hgr', hfv', hlo'⟩ := hclose0 xc hstep hrepc
  have hrecl := hrec.2.2.2
  rw [hr] at hrecl
  have hlv : A.LiveH x.σ v := hrecl.2.1
  have hslv : A.LiveH x.σ (hslot x0.hs (sVal true)) := by
    refine H.hP.live_mpr _ _ (by rw [← hst0]; exact hrep0.img.wf2) ?_
    obtain ⟨w, hw⟩ := rpv_node_of_decodeE (dec_BI_VAL_REDUCE_NAT hrep0.pins)
    obtain ⟨ent, hent, -⟩ := node?_eq_some hw
    rw [← hst0]; exact ⟨ent, hent⟩
  have hv32' : @LT.lt Nat instLTNat v (2 ^ 32) := hv32
  have hdi' : s.regs.rdi.toBitVec.toNat = v := by
    rw [hdi, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by lia)
  have hsi' : s.regs.rsi.toBitVec.toNat = hslot x0.hs (sVal true) := by
    rw [hsi, BitVec.toNat_setWidth]
    have := (x0.hs.getD (sVal true) 0#32).isLt
    exact Nat.mod_eq_of_lt (by lia)
  simp only [KMemR, KStackR]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_left (sepConj_mono_right hcl))) ?_
  rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia)]
  xrun hk
  xcallHe H.hD with (⟨x.S, x.B, x.d, x.σ, g', x.lo, ⟨0, v, hslot x0.hs (sVal true)⟩⟩ : AArgsR A DArgs)
    (frame := Fr)
  case hd => decide
  case hmem =>
    simp only [defeqDCR, amCR, ACellsR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64, memRegion_zero]
    xnormt
    xentU
  case hal => ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hargs =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hdv : ((A.C.store x.σ.core).decodeE v).isSome := hrecl.2.2
    have hdsl : ((A.C.store x.σ.core).decodeE (hslot x0.hs (sVal true))).isSome := by
      have hd : (stOR A x.σ).decodeE (hslot x0.hs (sVal true)) = some (reduceDeclPin reduceNatName) := by
        rw [← hst0]; exact dec_BI_VAL_REDUCE_NAT hrep0.pins
      show ((stOR A x.σ).decodeE _).isSome
      rw [hd]; rfl
    exact ⟨h14, h15, ⟨hdi', hsi', by first | rfl | simp, ⟨hlv, hdv⟩, ⟨hslv, hdsl⟩⟩, hlo', by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)⟩
  case hacc =>
    simp only [defeqDCR, amCR, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    refine ⟨⟨hA, hdacc⟩, ?_⟩
    have hb := hsa.below (n := 32) (by lia)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
  case hstk =>
    simp only [Reg64s.get64]
    have hb := hsa.below (n := 32) (by lia)
    rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at hb
    exact hb.guard (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))
  case hend =>
    intro ra' a' s' hends hm'
    exact Runs.done (Or.inl (Or.inr ⟨hends.trans h14' h15' hkept, by xdrop hm'⟩))
  case hret =>
  intro s1 _
  simp only [defeqDCR, amCR]
  refine wpS_open2 (fun bv p1 hp => ?_)
  obtain ⟨hm1, hz1, hg1⟩ := hp
  simp only [resZ, afterCall] at hz1
  have hlo1 := A.lo_grows _ _ _ _ _ hg1 hlo'
  refine wpS_held (V := A.V x.S x.B p1.1 p1.2) (Rest := ?resthH1) ?enthH1 (fun hH1 => ?_)
  case enthH1 =>
    try simp only [ACellsR]
    xent
  obtain ⟨x1, F1, hsplit1, h1S, h1B, h1st, h1V, h1lo, hrep1, hacc1, hclose1, hmake1⟩ :=
    H.hP.split x.S x.B p1.1 p1.2 x.lo hlo1 hH1
  have hhl1 : x1.hs.length = 4096 := hrep1.pins.1
  obtain ⟨-, -, -, hqh1, -⟩ := hacc1 hA
  have hr8560 : RdOK (s.regs.r14.toBitVec + 8560#64) 4 := by
    have := hqh1.sub (4 * 92) 4 (by rw [hhl1]; lia)
    rw [h14, ← h1S]; rwa [BitVec.add_assoc] at this
  simp only [ACellsR, callEntry, Reg64s.get64, Reg64s.set64, memRegion_zero]
  refine wpS_ent (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
    (sepConj_mono_right hsplit1))))) ?_
  simp only [QCells, ConLecheX86.Prove.F9.PinsB.HCells]
  rw [h1S, h1B, ← h14, ← h15]
  xrun hk
  ·
    xend
    exact Or.inr ⟨giveUpAt_of GiveUp.decline h14' h15' rfl hkept, by xdrop hm⟩
  ·
    rename_i hax _ _
    have hbt : bv = true := hz1.mp (fun h0 => by rw [h0] at hax; exact absurd hax (by decide))
    subst hbt
    xcut (KCutR.app (A := A) ⟨true, cvF2, v, x0, F0⟩ cN p1.1 p1.2 x1 F1)
    · refine ⟨⟨hrsp, hbp, h14', h15', rfl, hkept, hrbx, h12, h13, hv32, hKC'⟩, hSp', hel', htg', ?_,
        A.grows_trans hgr' hg1, hlo1, ?_, ⟨h1S, h1B, h1st, h1V, h1lo, hrep1, hacc1 hA, hclose1, hmake1, hH1⟩, ?_, rfl⟩
      · dsimp only [fvxR] at hm1; rw [hfv'] at hm1; exact hm1
      · rw [H.hfv, H.hfv, rpv_liftC_view hm1]
      · show BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.r13.toBitVec) = BitVec.ofNat 64 v
        rw [h13]; exact rpv_zext_v hv32
    · simp only [KMemR, KStackR, QCells, ConLecheX86.Prove.F9.PinsB.HCells]
      rw [stack_split x.lo s.regs.rsp.toBitVec 8 (by lia), h1S, h1B, ← h14, ← h15]
      xsep hm
  ·
    exfalso
    rename_i hz
    rw [h12'] at hz
    exact absurd hz (by decide)
end Regions
end ConLecheX86.F2.Prove.F9.PinsC.ReducePin
