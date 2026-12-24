import ConLecheX86.Hand.Prove.F7.ProjLazyBase
import ConLecheX86.Prove.F7.UnfoldDefBase
import ConLecheX86.F2.Prove.F7.KSpine
import ConLecheX86.F2.Prove.F7.KEnv
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Whnf
import ConLecheX86.F2.Prove.F5c.ConstAtC
import ConLecheX86.F2.Prove.F7.KWalk
import ConLecheX86.F2.Prove.F7.ReduceNatC
import ConLecheX86.F2.Prove.F7.ReduceNatBase
import ConLecheX86.F2.Prove.F7.WcR3Aux
import ConLecheX86.F2.Prove.F7.WcallK2
import ConLecheX86.F2.Prove.F7.KPadsKeptLaws
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.Env
open_if_ns ConLecheX86.F2.Prove.Store ConLecheX86.F2.Prove.Env

namespace ConLecheX86.Hand.Prove.F7.ProjLazy
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

open ConLecheX86.Hand.Model.ProjLazy

noncomputable section

/-! ## Numbers of the spine buffer -/

/-- The buffer holds its `k` cells. -/
theorem bf_bufSz_ge (k : Nat) : 4 * k ≤ ConLecheX86.Prove.F7.WhnfCore.bufSz k := by
  unfold ConLecheX86.Prove.F7.WhnfCore.bufSz; lia

/-- The buffer's padding is below 16 bytes. -/
theorem bf_bufSz_lt (k : Nat) : ConLecheX86.Prove.F7.WhnfCore.bufSz k < 4 * k + 16 := by
  unfold ConLecheX86.Prove.F7.WhnfCore.bufSz; lia

/-- The buffer's size keeps the stack pointer 16-aligned. -/
theorem bf_bufSz_mod (k : Nat) : ConLecheX86.Prove.F7.WhnfCore.bufSz k % 16 = 0 := by
  unfold ConLecheX86.Prove.F7.WhnfCore.bufSz; lia

/-- `r * 4` at a 64-bit register holding `i`. -/
theorem bf_mul4 {r : BitVec 64} {i : Nat} (h : r.toNat = i) : r * 4#64 = BitVec.ofNat 64 (4 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, h]
  lia

/-- A live expression of a well-formed store decodes. -/
theorem bf_decode {st : Store} (hwf : st.WF) {h : Handle} (hl : LiveE st h) : (st.decodeE h).isSome := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (show (st.viewE? h).isSome = true from hl)
  exact ConLecheX86.Link.decodeE_isSome_of_view hwf hv

/-- Nine fuel steps taken from a fuel word of at least nine. -/
theorem bf_fuel_sub9 {φ : Nat} (h1 : 9 ≤ φ) (h2 : φ < 2 ^ 64) :
    BitVec.ofNat 64 φ - 9#64 = BitVec.ofNat 64 (φ - 9) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  lia

/-- The borrow of `subq $9` not taken: the fuel word holds at least nine. -/
theorem bf_fuel_ge9 {φ : Nat} (h : (BitVec.ofNat 64 φ).ult 9#64 = false) (h2 : φ < 2 ^ 64) : 9 ≤ φ := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not] at h
  lia

section Region

variable (W : ConLecheX86.F2.Prove.F7.KView) [XHost] (K : EnvV → Nat → Bool → KnotH) (L : Lim2)

set_option maxHeartbeats 40000000 in
/-- **The spine buffer and the choice of the term to walk**: from every state the cut `buf` admits, every run
reaches the cut `walk` (the arguments in the buffer, `rdi` the field at the answer 0 and the body at the answer 1)
or a give-up of `spine_fill`. -/
theorem r_buf {k : Nat} (hk : XInfixAt codePL k) (npl f : Nat) (x : KArgs (ConLecheX86.F2.Prove.F7.KView.withEnv W) PL) (R : SepProp) (ra : Int64) (t : MachineData)
    (hSF : ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill"))
    (g : G W) (na b f' a w : Nat) :
    (cuts W K L npl f x R ra t).Region ((plC W K L npl f).Outcome 0 x R ra t) (.buf g na b f' a w) := by
  xenter hk
  obtain ⟨⟨hsp, hdf, hkept, h14, h15, hbx, hal8, hlimt, hargs, hacc, hrep, hgeo, hext, hφ, hpk⟩, h12, h13, hlf, hlb,
    hna1, ha1, hnk, hcx, hlimsp, hroom, hkw, htie⟩ := hpre
  have hargsC := hargs
  have haccC := hacc
  obtain ⟨hS, hB, ⟨hdi, hsi, hdx, hcxd, hsn, hpe, -⟩, hrep0, hφn, hφt, hlim, hneed⟩ := hargs
  obtain ⟨hacc0, -, harea⟩ := hacc
  have hwf := hrep.1.wf
  have hpe1 : LiveE g.σ1.store x.a.pe := ConLecheX86.Prove.F7.LiveE.ext hext hpe
  have hpe32 : x.a.pe < 4294967296 := ConLecheX86.Prove.F7.LiveE.lt32 hwf hpe1
  simp only [ConLecheX86.Model.Handle] at hpe32
  have hf32 := @id (f' < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hwf hlf)
  have hb32 := @id (b < 4294967296) (ConLecheX86.Prove.F7.LiveE.lt32 hwf hlb)
  have hacc1 := ConLecheX86.F2.Prove.F7.KAcc.of_geom hacc0 hgeo
  have hB4 := bf_bufSz_ge na
  have hBm := bf_bufSz_mod na
  have hBlt := bf_bufSz_lt na
  have hrl := s.regs.rsp.toBitVec.isLt
  have htl := t.regs.rsp.toBitVec.isLt
  have hcxl := s.regs.rcx.toBitVec.isLt
  have hsl : cStackSlack = 331776 := rfl
  have hspN : s.regs.rsp.toBitVec.toNat + 72 = t.regs.rsp.toBitVec.toNat := by
    have := congrArg BitVec.toNat hsp
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := harea.2.1
    lia
  have hrcx : s.regs.rcx.toBitVec = BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) := by
    apply BitVec.eq_of_toNat_eq; rw [hcx, BitVec.toNat_ofNat]; lia
  have hbufN : (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat =
      s.regs.rsp.toBitVec.toNat - ConLecheX86.Prove.F7.WhnfCore.bufSz na := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hback : s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) +
      BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) = s.regs.rsp.toBitVec := BitVec.sub_add_cancel _ _
  have hal0 : s.regs.rsp.toBitVec.toNat % 16 = 0 := by lia
  have hareaS : StackArea x.lo s.regs.rsp.toBitVec := by
    have := harea.below (n := 72) (by
      show x.lo.toNat + 72 ≤ t.regs.rsp.toBitVec.toNat; lia)
    rwa [show t.noMem.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec by
      show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec
      rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)] at this
  have hareaB : StackArea x.lo (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) - 8#64) := by
    have := hareaS.below (n := ConLecheX86.Prove.F7.WhnfCore.bufSz na + 8) (by lia)
    rwa [show s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na + 8) =
        s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) - 8#64 by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia] at this
  have hwr : WrOK (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) (4 * na) := by
    refine hareaS.2.2.within ?_
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
  have hS14 : s.regs.r14.toBitVec = x.S := by rw [h14]; exact hS
  have hFbB : s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) + s.regs.rcx.toBitVec =
      s.regs.rsp.toBitVec := by
    rw [hrcx]; exact hback
  have hareaT := @id (StackArea x.lo t.regs.rsp.toBitVec) harea
  obtain ⟨hsrF, -⟩ : StackAt 72 t.regs.rsp.toBitVec := hareaT.guard (by lia)
  rw [show t.regs.rsp.toBitVec - BitVec.ofNat 64 72 = s.regs.rsp.toBitVec by rw [← hsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), ← hFbB]
    at hsrF
  simp only [MemA] at hmem ⊢
  xrun hk
  rw [hrcx]
  refine ConLecheX86.F2.Prove.F7.WhnfCore.R3Aux.wpS_callSpineFillR (ConLecheX86.F2.Prove.F7.KView.withEnv W)
    (F := memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) +
        BitVec.ofNat 64 (4 * na)) (ConLecheX86.Prove.F7.WhnfCore.bufSz na - 4 * na) ∗
      FrA ra t (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na) + s.regs.rcx.toBitVec)
        (some (BitVec.ofNat 64 b)) (BitVec.ofNat 32 a) (BitVec.ofNat 32 w) ∗ R)
    (fun mm pr => X86WP.tgt_label (M := fun _ => True) mm trivial pr) hSF x g.x1 g.σ1 g.φ1 emp x.a.pe
    (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)) na ?hmem ?h14 ?h15 ?hrdi rfl
    h12 hpe1 hnk (by lia) hwr hrep hacc1 hareaB
    (by show x.lo.toNat + 8 ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat
        lia)
    (by show (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat % 16 = 0
        lia) hdf ?hret
  case hmem =>
    simp only [ConLecheX86.F2.Prove.F7.KAt]
    rw [hFbB]
    rw [ConLecheX86.Prove.F7.WhnfCore.R3Aux.r3_alloc_split (lo := x.lo) (r := s.regs.rsp.toBitVec)
      (B := ConLecheX86.Prove.F7.WhnfCore.bufSz na) (k := na) (by lia) hB4]
    xent
  case h14 => show s.regs.r14.toBitVec = x.S; rw [h14]; exact hS
  case h15 => show s.regs.r15.toBitVec = x.B; rw [h15]; exact hB
  case hrdi =>
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rbx.toBitVec)).toNat = x.a.pe
    simp only [BitVec.toNat_setWidth]
    lia
  case hret =>
    intro s3 args hargs
    obtain ⟨hlen0, hlargs0⟩ := ConLecheX86.Prove.F7.WhnfCore.R3Aux.appArgs_facts hwf x.a.pe [] args 0 na hargs hnk
    have hlen : args.length = na := by simpa using hlen0
    have hlargs := @id (∀ v ∈ args, LiveE g.σ1.store v) (hlargs0 (by simp))
    have hcsl : (args.map (BitVec.ofNat 32)).length = na := by rw [List.length_map, hlen]
    have happ : Red.appArgsArr x.a.pe g.σ1 = .ok (args.toArray, g.σ1) :=
      ConLecheX86.Link.Red.appArgsArr_ok.mpr ⟨args, hargs, rfl, rfl⟩
    have ht1 : Tie W K L f x (plWalkO L x.fe x.e x.a.sn x.a.i x.a.pe na b f' a w args.toArray)
        g.σ1 := Tie.bind W K L htie happ
    have hlimW : x.lim.toNat ≤ (s.regs.rsp.toBitVec - BitVec.ofNat 64 (ConLecheX86.Prove.F7.WhnfCore.bufSz na)).toNat := by
      rw [hbufN]; lia
    have hbaseW : ∀ s' : MachineData,
        s'.df = false → s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.regs.rbx = s.regs.rbx →
        BaseAt W K L npl f x t g s.regs.rsp.toBitVec s' := by
      intro s' e2 e3 e4 e5
      refine ⟨hsp, e2, hkept, ?_, ?_, ?_, hal8, hlimt, hargsC, haccC, hrep, hgeo, hext, hφ, hpk⟩
      · rw [e3]; exact h14
      · rw [e4]; exact h15
      · rw [e5]; exact hbx
    simp only [ConLecheX86.F2.Prove.F7.KAt, FrA, Slot]
    xrun hk
    ·
      rename_i hz
      have ha0 : a = 0 := by
        rcases (by lia : a = 0 ∨ a = 1) with h | h
        · exact h
        · subst h; simp at hz
      xcut (.walk g na b f' a w args)
      · refine ⟨hbaseW _ (by first | rfl | exact hdf) rfl rfl rfl, ?_, h12, h13, ?_, hlf, hlb, hna1, ha1, hnk, hargs, hlen, hlargs, hlimW,
          by rw [hbufN]; lia, hkw, ht1⟩
        · show s.regs.rcx.toBitVec.toNat = _
          exact hcx
        · rw [if_pos ha0]
          exact ConLecheX86.Prove.F7.UnfoldDef.zext32 h13 hf32
      · rw [hrcx] at hm
        simp only [MemW, FrA, Slot, hcsl]
        xsep hm
    ·
      rename_i hnz
      have ha0 : a ≠ 0 := by
        rintro rfl; simp at hnz
      xcut (.walk g na b f' a w args)
      · refine ⟨hbaseW _ (by first | rfl | exact hdf) rfl rfl rfl, ?_, h12, h13, ?_, hlf, hlb, hna1, ha1, hnk, hargs, hlen, hlargs, hlimW,
          by rw [hbufN]; lia, hkw, ht1⟩
        · show s.regs.rcx.toBitVec.toNat = _
          exact hcx
        · rw [if_neg ha0]
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          lia
      · rw [hrcx] at hm
        simp only [MemW, FrA, Slot, hcsl]
        xsep hm

end Region

end

end ConLecheX86.Hand.Prove.F7.ProjLazy
