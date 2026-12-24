import ConLecheX86.F2.Prove.UwL.RABase
import X86WP.Loop.Tactic

open Kraken.X64

open ConLeche
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Model.M3c ConLecheX86.Link ConLecheX86.Prove.Store ConLecheX86.Link.Head
open ConLecheX86.F2.Prove.F7
open ConLecheX86.F2.Prove.F7.Loop (HDL limW uwlC resUW costUW)
open ConLecheX86.Prove.F7 (LiveE KnotWords fuelTop cStackSlack LimitCell FuelCell TowerCell)
open ConLecheX86.F2.Prove.F5.HLB (live_facts2 tag32u)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.UwL

variable {W : KView} {E : Env} {nc nd nm k : Nat} [XHost]

set_option maxHeartbeats 4000000 in
/-- The way back: the 1,104 bytes given back, the counting walk from `e`. -/
theorem r_wback (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) : Reg W E .wback := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr10, hNR, happ⟩ := hpre
  have hnu := hF.nu
  have hneed := hF.need
  have hrl := t.regs.rsp.toBitVec.isLt
  have hrb : s.regs.rsp.toBitVec + 1104#64 = t.regs.rsp.toBitVec - 40#64 := by rw [hrsp]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  have h1104 : x.lo.toNat + 1104 ≤ (s.regs.rsp.toBitVec + 1104#64).toNat := by rw [hrb]; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  xrun hk
  xcut (.sl x.a.i 0)
  · exact ⟨hW.regs rfl rfl hW.df, ⟨hrb, hrbx⟩, hr10, hNR, ConLecheX86.Prove.F7.UnfoldDef.zext32 hrbx hF.e32, by trivial, ⟨rfl, rfl⟩, happ⟩
  · simp only [MemA, Knot, g0]
    rw [walk_split1104 h1104]
    xnormt
    simp only [MemW, Knot, g0, List.length_nil, List.map_nil, ConLecheX86.Prove.Store.pointsToWords32_nil, emp_sepConj, Nat.mul_zero, Nat.sub_zero] at hm
    xsep hm
  · have := hF.e32; lia

set_option maxHeartbeats 4000000 in
/-- The counting walk: two applications a turn. -/
theorem r_sl (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (cur : Handle) (j : Nat) : Reg W E (.sl cur j) := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr10, hNR, hdx, hr12, ⟨hnum, hfn⟩, f, a, hv⟩ := hpre
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hW.r15]; exact hF.r15
  have hok := hF.rep.1
  have hB := hF.rdB
  rw [← h15] at hB
  have hj64 : j + 2 < 2 ^ 64 := by
    obtain ⟨kk, hkk, hle⟩ := num_live hok.wf (h := cur) (n := j) (by rw [LiveE, hv]; rfl)
    rw [← hnum] at hkk
    have := numArgsS_le2 (x.a.i + 1) (Nat.lt_succ_self _) hkk
    have := hF.e32
    lia
  obtain ⟨-, ⟨hu1, hu2⟩, h1, h2, h32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hv
  obtain ⟨hf, ha, hlf, -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hv
  obtain ⟨vf, hvf⟩ := Option.isSome_iff_exists.mp hlf
  obtain ⟨htagf, hflf, hf1, hf2, hf32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf
  have hu1' : x.x.img.us.getD (cur + 1) 0#32 = BitVec.ofNat 32 f := hu1
  have hfv : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat = f := by
    rw [hdx, hu1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf32
  simp only [MemA, Knot, g0, KCells, StoreCells2]
  rw [← h15]
  xrun hk
  ·
    have hb := ‹BitVec.setWidth 8 _ = 5#8›
    rw [hfv] at hb
    obtain ⟨f', a', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf hb
    obtain ⟨hw1, -⟩ := hflf
    have hw1' : x.x.img.us.getD (f + 1) 0#32 = BitVec.ofNat 32 f' := hw1
    obtain ⟨hf', -, hlf', -⟩ := ConLecheX86.F2.Prove.F5.Spine.app_kids hok.wf hvf
    obtain ⟨vf', hvf'⟩ := Option.isSome_iff_exists.mp hlf'
    obtain ⟨htagf', -, -, hf'2, hf'32⟩ := ConLecheX86.F2.Prove.F5.Spine.live_facts hok hvf'
    have hf'v : (BitVec.setWidth 64 (x.x.img.us.getD
        ((BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 1) 0#32)).toNat + 1) 0#32)).toNat = f' := by
      rw [hfv, hw1']; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hf'32
    have hnum2 : Red.numArgsS x.σ.store x.a.i 0 = Red.numArgsS x.σ.store f' (j + 2) := by
      rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hvf hf']
    have hfn2 : Red.appFnS x.σ.store x.a.i = Red.appFnS x.σ.store f' := by
      rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hvf hf']
    xrun hk
    · have hb' := ‹BitVec.setWidth 8 _ = 5#8›
      rw [hf'v] at hb'
      obtain ⟨f'', a'', rfl⟩ := ConLecheX86.F2.Prove.F5.Spine.app_of_tag htagf' hb'
      xcut (.sl f' (j + 2))
      · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hNR, hf'v, ?_, ⟨hnum2, hfn2⟩, f'', a'', hvf'⟩
        rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]; lia
      · simp only [MemA, Knot, g0, KCells, StoreCells2]
        rw [← h15]
        xsep hm
      · simp only [Handle] at *; lia
    · have hb' := ‹(BitVec.setWidth 8 _ == 5#8) = false›
      rw [hf'v] at hb'
      have hna' := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf' hb'
      xcut (.sldone f' (j + 2))
      · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hNR, hf'v, ?_,
          by rw [hnum2, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf' hna'], by rw [hfn2, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf' hna']⟩
        rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]; lia
      · simp only [MemA, Knot, g0, KCells, StoreCells2]
        rw [← h15]
        xsep hm
      · lia
  ·
    have hb := ‹(BitVec.setWidth 8 _ == 5#8) = false›
    rw [hfv] at hb
    have hna := ConLecheX86.F2.Prove.F5.Spine.not_app_of_tag htagf hb
    xcut (.sldone f (j + 1))
    · refine ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hNR, hfv, ?_,
        by rw [hnum, ConLecheX86.F2.Prove.F5.Spine.numArgsS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.numArgsS_other hvf hna],
        by rw [hfn, ConLecheX86.F2.Prove.F5.Spine.appFnS_app hv hf, ConLecheX86.F2.Prove.F5.Spine.appFnS_other hvf hna]⟩
      rw [BitVec.toNat_add, hr12, BitVec.toNat_ofNat]; lia
    · simp only [MemA, Knot, g0, KCells, StoreCells2]
      rw [← h15]
      xsep hm
    · lia

set_option maxHeartbeats 4000000 in
/-- The end of the count: the head is a constant; its name's link word says whether `env_find` is asked. -/
theorem r_sldone (hk : XInfixAt Code.code k) (hL : Laws W E) (hC : Callees W E nc nd nm) (hd : Handle) (j : Nat) : Reg W E (.sldone hd j) := by
  intro x R ra t hE hu
  xenter hk
  have hF := hE.facts
  obtain ⟨hW, ⟨hrsp, hrbx⟩, hr10, hNR, hdx, hr12, hnum, hfn⟩ := hpre
  have h15 : s.regs.r15.toBitVec = x.B := by rw [hW.r15]; exact hF.r15
  have hB := hF.rdB
  rw [← h15] at hB
  obtain ⟨nn, hH⟩ := head_at hF hu hfn
  have h32 := hH.h32
  have h8 := hH.h8
  have h5 := hH.nm5
  have hbp : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec)).toNat = hd := ConLecheX86.Prove.F7.UnfoldDef.zext32 hdx h32
  have hdi : (BitVec.setWidth 64 (x.x.img.us.getD (s.regs.rdx.toBitVec.toNat + 2) 0#32)).toNat = nn := by
    rw [hdx, hH.name]; exact ConLecheX86.F2.Prove.F5.Spine.unit_zext hH.nm32
  simp only [MemA, Knot, g0, KCells, StoreCells2]
  rw [← h15]
  xrun hk
  · xcut (.ef0 hd nn j)
    · exact ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hNR, hbp, hdi, hr12, hnum, hfn, hH.view⟩
    · simp only [MemA, Knot, g0, KCells, StoreCells2]
      rw [← h15]
      xsep hm
  · xcut (.efk x.φ hd j)
    · exact ⟨hW.regs rfl rfl hW.df, ⟨hrsp, hrbx⟩, hr10, hNR, hbp, hr12, hnum, hfn⟩
    · simp only [MemA, Knot, g0, KCells, StoreCells2]
      rw [← h15]
      xsep hm

end ConLecheX86.F2.Prove.UwL
