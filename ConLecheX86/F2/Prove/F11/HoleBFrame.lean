import ConLecheX86.F2.Prove.F11.HoleBLib
import ConLecheX86.Prove.F11.HoleMFrame
import ConLecheX86.F2.Prove.F11.FvAtMBase
import ConLecheX86.F2.Prove.F11.RfvPolicy

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.Prove.F9 (pointsToWords32RO)
namespace ConLecheX86.F2.Prove.F11.RfvB.HoleM

open ConLecheX86.F2.Prove.F11.Replace (rfvList_nil)

open ConLecheX86.Prove.F11 (WalkCells HsRO)
open ConLecheX86.Prove.F11.Rfv (HoleRO HolesRO FvRO rfvKind optH)
open ConLecheX86.Prove.F11.Rfv.HoleM (bufSz Recs Mine Junk holeAt HoleOK P3 szAt sat_drop and_m16 wpS_byMem2
  holeRO_eq holesRO_split ro32_small_sat)
open ConLecheX86.Prove.F11.Replace (FvMapOK)
open ConLecheX86.F2.Prove.F11.Replace
variable [XHost]

/-- The memory at the frame cut with the hole `m'` opened. -/
def MemF {V : Tables2} (dd : Nat) (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (prog : List NestHole)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (m' : Nat) (hw : List (BitVec 64))
    (dvs : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗
    memRegion (t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (dd - 24) ∗
    ((RC x t (LS.ofArgs x) ∗ ((holeAt mw m' ↦₆₄ᵣ* hw) ∗ ((hw.getD 1 0#64) ↦₃₂ᵣ* dvs) ∗
      Junk t.regs.rbx.toBitVec prog mw cw nvs pvs m')) ∗ R)

theorem mem0_open {V : Tables2} {dd : Nat} {x : RA V} {R : SepProp} {ra : Int64} {t : MachineData}
    {prog : List NestHole} {mw cw : List (BitVec 64)} {nvs pvs : List (BitVec 32)} {m' : Nat}
    (hlt : m' < prog.length) (h16 : 16 ≤ dd - 24) {m : Mem 64}
    (hm : m ⊨ Mem0 dd x R ra t prog mw cw nvs pvs) :
    ∃ hw dvs, HoleOK (prog.getD m' default) (holeAt mw m') hw dvs ∧
      m ⊨ MemF dd x R ra t prog mw cw nvs pvs m' hw dvs := by
  simp only [Mem0, Mine] at hm
  rw [holesRO_split m' _ prog hlt] at hm
  rw [holeRO_eq] at hm
  simp only [sepExists_sepConj, sepConj_sepExists] at hm
  obtain ⟨hh, ⟨hw, vs, hp⟩, hk⟩ := hm
  simp only [sepConj_assoc] at hp
  simp only [sepConj_pure_left_comm] at hp
  simp only [pure_sepConj] at hp
  obtain ⟨⟨⟨hl4, hcn, hlv, hnds, hrd⟩, ⟨hdv, hdrd⟩⟩, hp⟩ := hp
  have hsat : m ⊨ _ := ⟨hh, hp, hk⟩
  have hsmall := ro32_small_sat (A := hw.getD 1 0#64)
    (B := t.regs.rsp.toBitVec - 24#64 - BitVec.ofNat 64 (dd - 24)) (vs := vs) h16 (sat_drop ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ P3 t ∗
    RC x t (LS.ofArgs x) ∗ (t.regs.rbx.toBitVec ↦₆₄ᵣ* mw) ∗ (mw.getD 1 0#64 ↦₆₄ᵣ* cw) ∗
    (cw.getD 1 0#64 ↦₃₂ᵣ* nvs) ∗ (cw.getD 4 0#64 ↦₃₂ᵣ* pvs) ∗ HolesRO (mw.getD 2 0#64 + 8#64) (List.take m' prog) ∗
    ((mw.getD 2 0#64 + 8#64 + BitVec.ofNat 64 (32 * m')) ↦₆₄ᵣ* hw) ∗
    HolesRO (mw.getD 2 0#64 + 8#64 + BitVec.ofNat 64 (32 * m') + 32#64) (List.drop (m' + 1) prog) ∗ R)
    (by xent) hsat)
  have hlen : vs.length = (prog.getD m' default).key.ds.length := by rw [← hdv, List.length_map]
  refine ⟨hw, vs, ⟨hl4, hcn, hlv, hnds, hrd, hdv, hdrd, by rw [← hlen]; exact hsmall⟩, ?_⟩
  refine Satisfies.mono ?_ hsat
  simp only [MemF, Junk, holeAt]
  xent

set_option maxHeartbeats 4000000 in
theorem r_frame {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (hc : RfvCallees V dm)
    (x : RA V) (R : SepProp) (ra : Int64) (t : MachineData) (ctx : NestCtx) (prog : List NestHole) (N : Nat)
    (mw cw : List (BitVec 64)) (nvs pvs : List (BitVec 32)) (he : EF V dm dd x t) (hF : x.F = .holeImg ctx prog N)
    (hr : Recs ctx N t.regs.rbx.toBitVec mw cw nvs pvs) (m' : Nat) :
    (cuts V dd x R ra t ctx prog mw cw nvs pvs).Region ((holeC V dm dd).Outcome dd x R ra t) (.frame m') := by
  xenter hk
  obtain ⟨hsp, ⟨hbx, h14, h15, hdf, hkept, hge⟩, h13, hle, hhi, hinv⟩ := hpre
  obtain ⟨hmlen, hm0, hm3, hmrd, hclen, hK, hNP, hplen, hlv, hcrd, hnv, hnrd, hpv, hprd⟩ := hr
  obtain ⟨⟨hok, hvok, hfok, hlev, h12lt, hlen, hwb, hmemo, hst, hlim48, hroom⟩, hdi32, -⟩ := he.args
  obtain ⟨hsa, hva, hrlim, hwgen, hrwb, hwA⟩ := he.acc
  dsimp only [MachineData.noMem] at hlev h12lt hroom hdi32 hsa hva hrlim hwgen hrwb
  have hdd := hroom hge
  have hd64 := he.dd64
  have hfok' : FvMapOK x.st (.holeImg ctx prog N) := hF ▸ hfok
  have hlev' : t.regs.r12.toBitVec.toNat ≤ N := by rw [hF] at hlev; exact hlev
  have hlt : m' < prog.length := by have := hfok'.1; lia
  refine wpS_byMem2 (fun m hm => mem0_open hlt (by lia) hm) fun hw dvs hho => ?_
  obtain ⟨hl4, hcn, hlvw, hnds, hrd, hdv, hdrd, hsmall⟩ := hho
  rw [← hbx] at hmrd
  rw [← h14] at hrlim
  have ht : t.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 24#64 := by rw [hsp]; exact (BitVec.sub_add_cancel _ _).symm
  simp only [MemF, P3, RC, RCells, WalkCells, LS.ofArgs, Junk, holeAt]
  rw [← hbx, ← h14, ← h15, ht]
  xnormt
  have h12b := t.regs.r12.toBitVec.isLt
  have hr13 : s.regs.r13.toBitVec - 1#64 = BitVec.ofNat 64 m' := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, h13]; simp only [BitVec.toNat_ofNat]; lia
  have hsh : BitVec.ofNat 64 m' <<< 5 = BitVec.ofNat 64 (32 * m') := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; simp only [BitVec.toNat_ofNat]
    lia
  have hha : mw.getD 2 0#64 + 8#64 + BitVec.ofNat 64 (32 * m') =
      mw.getD 2 0#64 + BitVec.ofNat 64 (32 * m') + 8#64 := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  rw [hha]
  have hrd' : RdOK (mw.getD 2 0#64 + BitVec.ofNat 64 (32 * m') + 8#64) 32 := by rw [← hha]; exact hrd
  xstep 6
  rw [hr13, hsh]
  xrun hk
  · xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, Satisfies.mono (by xaf) hm⟩
  · xend
    exact Or.inr ⟨⟨GiveUp.exhausted, h14, h15, hdf, hkept⟩, Satisfies.mono (by xaf) hm⟩
  · have h1 : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
    have h2 : BitVec.ult (s.regs.rsp.toBitVec - x.lim)
        (hw.getD 2 0#64 * 4#64 + 15#64 &&& 18446744073709551600#64) = false := by assumption
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h1 h2
    have hx4 : (hw.getD 2 0#64 * 4#64 + 15#64).toNat = 4 * (prog.getD m' default).key.ds.length + 15 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, hnds]; simp only [BitVec.toNat_ofNat]; lia
    have hsz : (hw.getD 2 0#64 * 4#64 + 15#64 &&& 18446744073709551600#64).toNat = szAt prog m' := by
      rw [and_m16 _ _ (by decide), hx4]; rfl
    have hszl : szAt prog m' ≤ 4 * (prog.getD m' default).key.ds.length + 15 := by
      simp only [szAt, bufSz]; lia
    have hszb : (hw.getD 2 0#64 * 4#64 + 15#64 &&& 18446744073709551600#64) = BitVec.ofNat 64 (szAt prog m') := by
      apply BitVec.eq_of_toNat_eq; rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)]
    have hspn : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
      rw [hsp, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; lia
    rw [hszb] at h2
    rw [BitVec.toNat_sub] at h2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by lia)] at h2
    have hroom' : szAt prog m' + 24 + x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by lia
    xcut (.ds m' hw dvs 0 [] (LS.ofArgs x))
    · refine ⟨?_, ⟨hbx, h14, h15, hdf, hkept, hge⟩, ?_, ?_, by first | rfl | trivial, ?_⟩
      · show s.regs.rsp.toBitVec - _ = _
        rw [hszb, hsp]
      · show _ = mw.getD 2 0#64 + 8#64 + BitVec.ofNat 64 (32 * m')
        exact hha.symm
      · show (BitVec.ofNat 64 m').toNat = m'
        simp only [BitVec.toNat_ofNat]; lia
      · exact ⟨⟨hl4, hcn, hlvw, hnds, hrd, hdv, hdrd, hsmall⟩, by lia, hhi, hinv, hroom', Nat.zero_le _, rfl,
          by rw [List.take_zero]; exact rfvList_nil, LS.OK.ofArgs he, by simp⟩
    · rw [region_top_split (r := s.regs.rsp.toBitVec) (d := dd - 24) (n := szAt prog m') (by lia) (by lia)]
        at hm
      rw [region_top_split (r := s.regs.rsp.toBitVec - BitVec.ofNat 64 (szAt prog m')) (d := dd - 24 - szAt prog m')
        (n := 8) (by lia) (by lia)] at hm
      simp only [MemD, P3, RC, RCells, WalkCells, LS.ofArgs, Junk, holeAt, List.map_nil,
        X86WP.Heap.pointsToWords32_nil, emp_sepConj, Nat.mul_zero, Nat.sub_zero]
      rw [← hbx, ← h14, ← h15, ht, show dd - 32 - szAt prog m' = dd - 24 - szAt prog m' - 8 by lia]
      xnormt
      rw [hha, show mw.getD 2 0#64 + BitVec.ofNat 64 (32 * m') + 8#64 + 32#64 =
        mw.getD 2 0#64 + BitVec.ofNat 64 (32 * m') + 40#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
      exact Satisfies.mono (by xent) hm
    · show 2 + ((prog.getD m' default).key.ds.length - 0) < 2 ^ 65
      lia

end ConLecheX86.F2.Prove.F11.RfvB.HoleM
